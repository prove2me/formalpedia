-- Prove2me | solution 1 for MetricTSPSublinear.mst_threshold_components
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:00.547866+00:00
-- url     : https://prove2.me/submissions/e7c08032-46b0-4695-b94a-37ca741f092b

import Mathlib
import Theorems.hex_50.hex_ac.Thm_MetricTSPSublinear_mst_path_bottleneck

open SimpleGraph

open scoped Classical in
theorem solution {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph (Fin (m + 1)), T'.IsTree → ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T'.edgeFinset, w e) :
    (∀ a b : Fin (m + 1), ∃ p : T.Walk a b, ∀ e ∈ p.edges, w e ≤ w s(a, b)) ∧
    ∀ (t : ℝ) (a b : Fin (m + 1)),
      (SimpleGraph.fromEdgeSet {e | w e < t}).Reachable a b →
      (SimpleGraph.fromEdgeSet {e | e ∈ T.edgeSet ∧ w e < t}).Reachable a b := by
  have hmm : ∀ a b : Fin (m + 1), ∃ p : T.Walk a b, ∀ e ∈ p.edges, w e ≤ w s(a, b) := by
    intro a b
    obtain ⟨p, hp⟩ := MetricTSPSublinear.mst_path_bottleneck (fun e => -w e) T hT
      (fun T' hT' => by
        have := hmin T' hT'
        simp only [Finset.sum_neg_distrib]; linarith) a b
    exact ⟨p, fun e he => by have := hp e he; linarith⟩
  have hwalk : ∀ (t : ℝ) {x y : Fin (m + 1)} (p : T.Walk x y), (∀ e ∈ p.edges, w e < t) →
      (fromEdgeSet {e | e ∈ T.edgeSet ∧ w e < t}).Reachable x y := by
    intro t x y p
    induction p with
    | nil => intro _; rfl
    | @cons x y z hxy p' ih' =>
      intro hp
      refine Reachable.trans (Adj.reachable ?_) (ih' fun e he => hp e (by simp [he]))
      simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet]
      exact ⟨⟨hxy, hp _ (by simp)⟩, hxy.ne⟩
  refine ⟨hmm, ?_⟩
  intro t a b hab
  obtain ⟨q⟩ := hab
  induction q with
  | nil => rfl
  | @cons u v x huv _ ih =>
    refine Reachable.trans ?_ ih
    have hw : w s(u, v) < t := by
      simp only [fromEdgeSet_adj, Set.mem_ofPred_eq] at huv; exact huv.1
    obtain ⟨p, hp⟩ := hmm u v
    exact hwalk t p fun e he => lt_of_le_of_lt (hp e he) hw
