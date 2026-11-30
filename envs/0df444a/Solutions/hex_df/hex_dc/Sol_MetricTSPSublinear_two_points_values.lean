-- Prove2me | solution 1 for MetricTSPSublinear.two_points_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:59:04.3544+00:00
-- url     : https://prove2.me/submissions/73ccae35-f470-4b2c-bcb2-447a13056b89

import Theorems.hex_6a.hex_ae.Thm_MetricTSPSublinear_cutLP_pair_diam
import Theorems.hex_92.hex_eb.Thm_MetricTSPSublinear_mst_ge_min_dist
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

open MetricTSPSublinear CombOpt.SpanningTree in
theorem solution (d : Fin 2 → Fin 2 → ℝ) (hd : DoublingMST.IsMetric d) :
    DoublingMST.mstWeight d = d 0 1 ∧ cutLP d Finset.univ = d 0 1 ∧
      MetricTSP.tspOpt d = 2 * d 0 1 := by
  classical
  have s01 := hd.2.1 0 1
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hmin : ∀ u v : Fin 2, u ≠ v → d 0 1 ≤ d u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hlow := mst_ge_min_dist (by norm_num) d hd (d 0 1) hmin
  norm_num at hlow
  -- the single edge is a spanning tree
  set T : Finset (Sym2 (Fin 2)) := {s(0, 1)} with hT
  have hconn : (DoublingMST.completeGraph 2).SpanConnected T := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · exact ⟨.cons s(0, 1) rfl (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges, hT]⟩
    · exact ⟨.cons s(0, 1) Sym2.eq_swap (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges, hT]⟩
    · exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  have hsp : (DoublingMST.completeGraph 2).IsSpanningTree T :=
    (isSpanningTree_iff_card _ T hconn).mpr (by simp [hT])
  have hTw : DoublingMST.treeWeight d T = d 0 1 := by
    unfold DoublingMST.treeWeight
    rw [hT, Finset.sum_singleton]
    show min (d 0 1) (d 1 0) = d 0 1
    rw [← s01, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ a b => exact le_min (hnn a b) (hnn b a)
  have hup : DoublingMST.mstWeight d ≤ d 0 1 := by
    unfold DoublingMST.mstWeight
    rw [← hTw]
    refine csInf_le ⟨0, ?_⟩ ⟨T, hsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  have hK : cutLP d Finset.univ = d 0 1 := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv]
    exact (cutLP_pair_diam d hd).1 0 1 (by decide)
  have htour : ∀ π : Equiv.Perm (Fin 2), MetricTSP.tourCost d π = 2 * d 0 1 := by
    intro π
    unfold MetricTSP.tourCost
    rw [Fin.sum_univ_two]
    have r0 : finRotate 2 0 = 1 := by decide
    have r1 : finRotate 2 1 = 0 := by decide
    rw [r0, r1]
    have hne : π 0 ≠ π 1 := fun h => by simpa using π.injective h
    have key : ∀ a b : Fin 2, a ≠ b → d a b + d b a = 2 * d 0 1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all <;> linarith
    exact key _ _ hne
  have hT2 : MetricTSP.tspOpt d = 2 * d 0 1 := by
    unfold MetricTSP.tspOpt
    have : {t : ℝ | ∃ π : Equiv.Perm (Fin 2), t = MetricTSP.tourCost d π} = {2 * d 0 1} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl⟩; exact htour π
      · rintro rfl; exact ⟨Equiv.refl _, (htour _).symm⟩
    rw [this, csInf_singleton]
  exact ⟨le_antisymm hup hlow, hK, hT2⟩
