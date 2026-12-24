import Target

private def P5.graph : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private theorem P5.connected : P5.graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have r0 : P5.graph.Reachable 0 0 := SimpleGraph.Reachable.rfl
  have r1 : P5.graph.Reachable 0 1 :=
    (show P5.graph.Adj 0 1 by norm_num [P5.graph]).reachable
  have r2 : P5.graph.Reachable 0 2 :=
    r1.trans (show P5.graph.Adj 1 2 by norm_num [P5.graph]).reachable
  have r3 : P5.graph.Reachable 0 3 :=
    r2.trans (show P5.graph.Adj 2 3 by norm_num [P5.graph]).reachable
  have r4 : P5.graph.Reachable 0 4 :=
    r3.trans (show P5.graph.Adj 3 4 by norm_num [P5.graph]).reachable
  fin_cases v <;> assumption

private theorem P5.complConnected : P5.graphᶜ.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have r0 : P5.graphᶜ.Reachable 0 0 := SimpleGraph.Reachable.rfl
  have r2 : P5.graphᶜ.Reachable 0 2 :=
    (show P5.graphᶜ.Adj 0 2 by norm_num [SimpleGraph.compl_adj, P5.graph]).reachable
  have r3 : P5.graphᶜ.Reachable 0 3 :=
    (show P5.graphᶜ.Adj 0 3 by norm_num [SimpleGraph.compl_adj, P5.graph]).reachable
  have r4 : P5.graphᶜ.Reachable 0 4 :=
    (show P5.graphᶜ.Adj 0 4 by norm_num [SimpleGraph.compl_adj, P5.graph]).reachable
  have r1 : P5.graphᶜ.Reachable 0 1 :=
    r3.trans (show P5.graphᶜ.Adj 3 1 by norm_num [SimpleGraph.compl_adj, P5.graph]).reachable
  fin_cases v <;> assumption

private noncomputable def P5.weight (G : SimpleGraph (Fin 5)) (i : Fin 5) : ℝ := by
  classical
  exact (G.degree i : ℝ)

private noncomputable def P5.energy (G : SimpleGraph (Fin 5)) (f : Fin 5 → ℝ) : ℝ := by
  classical
  exact (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2

private theorem P5.gap_le (G : SimpleGraph (Fin 5)) (hc : G.Connected) (f : Fin 5 → ℝ)
    (hmean : (∑ i, P5.weight G i * f i) = 0)
    (hpos : 0 < ∑ i, P5.weight G i * (f i)^2) :
    normalizedGap G ≤ P5.energy G f / (∑ i, P5.weight G i * (f i)^2) := by
  classical
  unfold normalizedGap
  rw [ite_eq_left hc]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨g, _, hp, rfl⟩
    apply div_nonneg _ hp.le
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by split <;> positivity
  · exact ⟨f, hmean, hpos, rfl⟩

private theorem P5.weights (i : Fin 5) : P5.weight P5.graph i = ![1, 2, 2, 2, 1] i := by
  classical
  simp only [P5.weight, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Fin.sum_univ_succ]
  fin_cases i <;> norm_num [P5.graph]

private theorem P5.complWeights (i : Fin 5) : P5.weight P5.graphᶜ i = ![3, 2, 2, 2, 3] i := by
  classical
  simp only [P5.weight, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Fin.sum_univ_succ]
  fin_cases i <;> norm_num [SimpleGraph.compl_adj, P5.graph]

private theorem P5.pathBound : normalizedGap P5.graph ≤ 1 / 3 := by
  let f : Fin 5 → ℝ := ![-1, -1, 0, 1, 1]
  have h := P5.gap_le P5.graph P5.connected f
    (by norm_num [P5.weights, Fin.sum_univ_succ, f])
    (by norm_num [P5.weights, Fin.sum_univ_succ, f])
  convert h using 1
  simp only [P5.weights]
  norm_num [P5.energy, Fin.sum_univ_succ, P5.graph, f]

private theorem P5.complBound : normalizedGap P5.graphᶜ ≤ 2 / 3 := by
  let f : Fin 5 → ℝ := ![-1, 3, -3, 3, -1]
  have h := P5.gap_le P5.graphᶜ P5.complConnected f
    (by norm_num [P5.complWeights, Fin.sum_univ_succ, f])
    (by norm_num [P5.complWeights, Fin.sum_univ_succ, f])
  convert h using 1
  simp only [P5.complWeights]
  norm_num [P5.energy, Fin.sum_univ_succ, SimpleGraph.compl_adj, P5.graph, f]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have claim := h 5 (by decide) P5.graph P5.connected P5.complConnected
  have bound : max (normalizedGap P5.graph) (normalizedGap P5.graphᶜ) ≤ 2 / 3 :=
    max_le (P5.pathBound.trans (by norm_num)) P5.complBound
  rw [show (2 : ℝ) / ((↑(5 : ℕ) : ℝ) - 2) = 2 / 3 by norm_num] at claim
  exact (not_lt_of_ge bound) claim
