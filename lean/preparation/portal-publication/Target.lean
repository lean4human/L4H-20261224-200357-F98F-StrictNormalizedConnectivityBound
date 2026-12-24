import Mathlib

open scoped BigOperators

noncomputable def normalizedGap {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let w : Fin n → ℝ := fun i => G.degree i
  exact if G.Connected then
    sInf {z | ∃ f : Fin n → ℝ,
      (∑ i, w i * f i) = 0 ∧ 0 < (∑ i, w i * (f i)^2) ∧
      z = ((∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2) /
        (∑ i, w i * (f i)^2)}
    else 0

noncomputable def normalizedPair {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  normalizedGap G + normalizedGap Gᶜ

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected → Gᶜ.Connected →
    2 / ((n : ℝ) - 2) < max (normalizedGap G) (normalizedGap Gᶜ)
