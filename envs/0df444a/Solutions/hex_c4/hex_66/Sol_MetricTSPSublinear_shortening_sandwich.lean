-- Prove2me | solution 1 for MetricTSPSublinear.shortening_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:10:24.298816+00:00
-- url     : https://prove2.me/submissions/2f2d21ca-1185-49f7-9c28-6eac6a0aeba5

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_82.hex_40.Def_DoublingMST_treeWeight
import Definitions.hex_04.hex_18.Def_DoublingMST_completeGraph
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree
import Definitions.hex_64.hex_e0.Def_MetricTSPSublinear_IsDominatedShortening
import Definitions.hex_40.hex_93.Def_MTSPR_MATH1

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hE : (DoublingMST.completeGraph n).IsSpanningTree E)
    (w' : Sym2 (Fin n) → ℝ) (hw' : IsDominatedShortening d E w') (u v : Fin n) :
    treeDist E w' u v ≤ d u v ∧ d u v ≤ treeDist E (DoublingMST.edgeCost d) u v ∧
      treeDist E (DoublingMST.edgeCost d) u v - d u v ≤ DoublingMST.treeWeight d E - ∑ e ∈ E, w' e := by
  obtain ⟨h0, hs, ht⟩ := hd
  have hcostmk : ∀ a b, DoublingMST.edgeCost d s(a, b) = d a b := by
    intro a b
    simp only [DoublingMST.edgeCost, Sym2.lift_mk]
    rw [hs b a, min_self]
  -- walk bound: d a b ≤ sum of edge costs along a walk
  have hwalk : ∀ {a b : Fin n} (q : (MTSP813.graphOf E).Walk a b),
      d a b ≤ (q.edges.map (DoublingMST.edgeCost d)).sum := by
    intro a b q
    induction q with
    | nil => simp [(h0 _ _).2 rfl]
    | @cons x y z h q ih =>
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, hcostmk]
      exact (ht x y z).trans (by linarith)
  have hac : (MTSP813.graphOf E).IsAcyclic := MTSPPK.isAcyclic_of_isForest hE.2
  have hreach : (MTSP813.graphOf E).Reachable u v := MTSPPK.reachIn_iff.mp (hE.1 u v)
  obtain ⟨q⟩ := hreach
  set p := q.bypass with hp
  have hpath : p.IsPath := q.bypass_isPath
  have hpe : p.edges.toFinset = pathEdges E u v := by
    ext e
    rw [List.mem_toFinset]
    exact ⟨fun he => MTSP813.mem_pathEdges_of_path hac p hpath e he,
      fun he => MTSP813.pathEdges_subset_walk p e he⟩
  have hup : d u v ≤ treeDist E (DoublingMST.edgeCost d) u v := by
    unfold treeDist
    rw [← hpe, List.sum_toFinset _ hpath.edges_nodup]
    exact hwalk p
  refine ⟨hw'.2 u v, hup, ?_⟩
  have hdiff : treeDist E (DoublingMST.edgeCost d) u v - treeDist E w' u v ≤
      DoublingMST.treeWeight d E - ∑ e ∈ E, w' e := by
    unfold treeDist DoublingMST.treeWeight
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (MTSP813.pathEdges_subset E u v)
    intro e he _
    have := (hw'.1 e he).2
    linarith
  have := hw'.2 u v
  linarith
