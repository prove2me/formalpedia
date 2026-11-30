-- Prove2me | solution 1 for MetricTSPSublinear.mst_le_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:46:56.215028+00:00
-- url     : https://prove2.me/submissions/d5762b5a-f755-4d06-8be8-243ce15d7287

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

open CombOpt.SpanningTree

namespace MstConnAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

def wreverse {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v : V} → G.Walk u v → G.Walk v u
  | _, _, .nil u => .nil u
  | _, _, .cons e h p => wappend (wreverse p) (.cons e (h.trans Sym2.eq_swap) (.nil _))

theorem wreverse_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v : V} → (p : G.Walk u v) →
    ∀ e, e ∈ (wreverse p).edges ↔ e ∈ p.edges
  | _, _, .nil _ => fun _ => Iff.rfl
  | _, _, .cons e' h p => by
    intro e
    show e ∈ (wappend (wreverse p) _).edges ↔ e ∈ e' :: p.edges
    rw [wappend_edges, List.mem_append, wreverse_edges p e, List.mem_cons]
    simp [CombOpt.SpanningTree.Graph.Walk.edges, or_comm]

theorem reroute {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} (e : E) {x y : V}
    (he : G.ends e = s(x, y)) (q : G.Walk y x) (F : Finset E) (hq : ∀ e' ∈ q.edges, e' ∈ F ∧ e' ≠ e) :
    {a b : V} → (r : G.Walk a b) → (∀ e' ∈ r.edges, e' ∈ F) →
      ∃ r' : G.Walk a b, ∀ e' ∈ r'.edges, e' ∈ F ∧ e' ≠ e
  | _, _, .nil a, _ => ⟨.nil a, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | _, _, .cons (u := a) (v := a') e' h' r, hr => by
    obtain ⟨r', hr'⟩ := reroute e he q F hq r (fun e'' he'' => hr e'' (by
      simp [CombOpt.SpanningTree.Graph.Walk.edges, he'']))
    by_cases hee : e' = e
    · subst hee
      have hs : s(a, a') = s(x, y) := h'.symm.trans he
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        refine ⟨wappend (wreverse q) r', fun e'' he'' => ?_⟩
        rw [wappend_edges, List.mem_append] at he''
        rcases he'' with h | h
        · exact hq e'' ((wreverse_edges q e'').mp h)
        · exact hr' e'' h
      · subst h1; subst h2
        refine ⟨wappend q r', fun e'' he'' => ?_⟩
        rw [wappend_edges, List.mem_append] at he''
        rcases he'' with h | h
        · exact hq e'' h
        · exact hr' e'' h
    · refine ⟨.cons e' h' r', fun e'' he'' => ?_⟩
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he''
      rcases he'' with rfl | h
      · exact ⟨hr e'' (by simp [CombOpt.SpanningTree.Graph.Walk.edges]), hee⟩
      · exact hr' e'' h

end MstConnAux

open MstConnAux in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e)
    (F : Finset (Sym2 (Fin n))) (hF : (DoublingMST.completeGraph n).SpanConnected F) :
    DoublingMST.mstWeight d ≤ DoublingMST.treeWeight d F := by
  classical
  have hbdd : BddBelow {w : ℝ | ∃ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T ∧
      DoublingMST.treeWeight d T = w} := by
    refine ⟨0, ?_⟩
    rintro w ⟨T, _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  induction hk : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    by_cases hT : (DoublingMST.completeGraph n).IsSpanningTree F
    · exact csInf_le hbdd ⟨F, hT, rfl⟩
    · have hnf : ¬ (DoublingMST.completeGraph n).IsForest F := fun h => hT ⟨hF, h⟩
      unfold CombOpt.SpanningTree.Graph.IsForest at hnf
      push Not at hnf
      obtain ⟨v, p, ⟨hnd, _, hlen⟩, hpF⟩ := hnf
      cases p with
      | nil => simp [CombOpt.SpanningTree.Graph.Walk.edges] at hlen
      | cons e h q =>
        have heF : e ∈ F := hpF e (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
        have hnd' : e ∉ q.edges := (List.nodup_cons.mp hnd).1
        have hq : ∀ e' ∈ q.edges, e' ∈ F ∧ e' ≠ e := by
          intro e' he'
          refine ⟨hpF e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he']), ?_⟩
          rintro rfl; exact hnd' he'
        have hF' : (DoublingMST.completeGraph n).SpanConnected (F.erase e) := by
          intro a b
          obtain ⟨r, hr⟩ := hF a b
          obtain ⟨r', hr'⟩ := reroute e h q F hq r hr
          exact ⟨r', fun e' he' => Finset.mem_erase.mpr ⟨(hr' e' he').2, (hr' e' he').1⟩⟩
        have hlt : (F.erase e).card < k := by
          rw [← hk]; exact Finset.card_erase_lt_of_mem heF
        have := ih _ hlt (F.erase e) hF' rfl
        have hsum : DoublingMST.treeWeight d (F.erase e) + DoublingMST.edgeCost d e =
            DoublingMST.treeWeight d F := by
          unfold DoublingMST.treeWeight
          exact Finset.sum_erase_add F _ heF
        linarith [hc0 e]
