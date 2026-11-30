-- Prove2me | solution 1 for MetricTSPSublinear.path_metric_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:31:04.970151+00:00
-- url     : https://prove2.me/submissions/b85c1484-918a-4d1c-8221-0475b1accec5

import Theorems.hex_a4.hex_54.Thm_MetricTSPSublinear_path_metric_cutLP
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2
import Theorems.hex_f4.hex_33.Thm_MetricTSPSublinear_claim_3_3
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open MetricTSPSublinear CombOpt.SpanningTree

namespace PathTightAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

end PathTightAux

open PathTightAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    DoublingMST.mstWeight (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = (n : ℝ) - 1 ∧
    cutLP (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) Finset.univ = (n : ℝ) - 1 ∧
    MetricTSP.tspOpt (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = 2 * ((n : ℝ) - 1) := by
  classical
  set p : Fin n → Fin n → ℝ := fun i j => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| with hp
  have hmet : DoublingMST.IsMetric p := by
    refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
    simp only [hp, abs_eq_zero, sub_eq_zero, Nat.cast_inj]
    exact Fin.val_inj
  have hK : cutLP p Finset.univ = (n : ℝ) - 1 := path_metric_cutLP n (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the path spanning tree
  set T : Finset (Sym2 (Fin (m + 1))) := Finset.univ.image (fun i : Fin m => s(i.castSucc, i.succ))
    with hT
  have hmemT : ∀ i : Fin m, s(i.castSucc, i.succ) ∈ T := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hfrom0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk 0 v,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (m + 1))
        s(k.castSucc, k.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
      intro e he
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq e h
      · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT k
  have hto0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk v 0,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(k.castSucc, k.succ) Sym2.eq_swap q, ?_⟩
      intro e he
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
      rcases he with h | h
      · rw [h]; exact hmemT k
      · exact hq e h
  have hconn : (DoublingMST.completeGraph (m + 1)).SpanConnected T := by
    intro u v
    obtain ⟨q1, hq1⟩ := hto0 u
    obtain ⟨q2, hq2⟩ := hfrom0 v
    refine ⟨wappend q1 q2, fun e he => ?_⟩
    rw [wappend_edges] at he
    rcases List.mem_append.mp he with h | h
    · exact hq1 e h
    · exact hq2 e h
  have hTcard : (T.card : ℤ) = Fintype.card (Fin (m + 1)) - 1 := by
    rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · push_cast; ring
    · intro i j hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective m h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  have hTsp : (DoublingMST.completeGraph (m + 1)).IsSpanningTree T :=
    (isSpanningTree_iff_card _ T hconn).mpr hTcard
  have hTw : DoublingMST.treeWeight p T = (m : ℝ) := by
    unfold DoublingMST.treeWeight
    rw [hT, Finset.sum_image]
    · have : ∀ i : Fin m, DoublingMST.edgeCost p s(i.castSucc, i.succ) = 1 := by
        intro i
        show min (p _ _) (p _ _) = 1
        simp only [hp, Fin.val_castSucc, Fin.val_succ]
        push_cast
        rw [show ((i : ℕ) : ℝ) - ((i : ℕ) + 1) = -1 by ring, show ((i : ℕ) : ℝ) + 1 - (i : ℕ) = 1 by ring]
        norm_num
      simp [this]
    · intro i _ j _ hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective m h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost p e := by
    intro e
    induction e with
    | _ a b => exact le_min (abs_nonneg _) (abs_nonneg _)
  have hMle : DoublingMST.mstWeight p ≤ (m : ℝ) := by
    unfold DoublingMST.mstWeight
    rw [← hTw]
    refine csInf_le ⟨0, ?_⟩ ⟨T, hTsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  have h32 := (claim_3_2 p hmet).2
  have h33 := claim_3_3 p hmet
  push_cast at hK ⊢
  have hM : DoublingMST.mstWeight p = (m : ℝ) := by
    apply le_antisymm hMle
    rw [hK] at h32; simpa using h32
  refine ⟨by rw [hM]; ring, by rw [hK], ?_⟩
  have h1 := le_trans (le_max_right _ _) h33.1
  have h2 := h33.2
  rw [hK] at h1 h2; rw [hM] at h2
  simp only [add_sub_cancel_right] at h1 h2 ⊢
  linarith
