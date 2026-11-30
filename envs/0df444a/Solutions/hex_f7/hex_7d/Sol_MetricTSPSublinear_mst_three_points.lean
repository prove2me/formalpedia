-- Prove2me | solution 1 for MetricTSPSublinear.mst_three_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:14.403137+00:00
-- url     : https://prove2.me/submissions/71246396-488b-4610-8ca9-1e8fe46f24fe

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace Mst3Aux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

/-- a two-edge path `a - b - c` through all vertices is connected -/
theorem path3_conn {n : ℕ} (a b c : Fin n) (hcov : ∀ u, u = a ∨ u = b ∨ u = c) :
    (DoublingMST.completeGraph n).SpanConnected {s(a, b), s(b, c)} := by
  classical
  have to_b : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk u b,
      ∀ e ∈ q.edges, e ∈ ({s(a, b), s(b, c)} : Finset (Sym2 (Fin n))) := by
    intro u
    rcases hcov u with rfl | rfl | rfl
    · exact ⟨.cons s(u, b) rfl (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · exact ⟨.cons s(b, u) Sym2.eq_swap (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  have from_b : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk b u,
      ∀ e ∈ q.edges, e ∈ ({s(a, b), s(b, c)} : Finset (Sym2 (Fin n))) := by
    intro u
    rcases hcov u with rfl | rfl | rfl
    · exact ⟨.cons s(u, b) Sym2.eq_swap (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · exact ⟨.cons s(b, u) rfl (.nil _), by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  intro u v
  obtain ⟨q1, hq1⟩ := to_b u
  obtain ⟨q2, hq2⟩ := from_b v
  refine ⟨wappend q1 q2, fun e he => ?_⟩
  rw [wappend_edges] at he
  rcases List.mem_append.mp he with h | h
  · exact hq1 e h
  · exact hq2 e h

end Mst3Aux

open Mst3Aux in
theorem solution (d : Fin 3 → Fin 3 → ℝ) (hd : DoublingMST.IsMetric d) :
    DoublingMST.mstWeight d = d 0 1 + d 1 2 + d 2 0 - max (d 0 1) (max (d 1 2) (d 2 0)) := by
  classical
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ a b => rw [hcmk]; exact hnn a b
  set P := d 0 1 + d 1 2 + d 2 0 with hP
  set mx := max (d 0 1) (max (d 1 2) (d 2 0)) with hmx
  set A : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(2, 0)} with hA
  have hAw : ∑ e ∈ A, DoublingMST.edgeCost d e = P := by
    rw [hA, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hcmk, hcmk, hcmk]; ring
  -- lower bound
  have hlow : ∀ T : Finset (Sym2 (Fin 3)), (DoublingMST.completeGraph 3).IsSpanningTree T →
      P - mx ≤ DoublingMST.treeWeight d T := by
    intro T hT
    have hnoloop : ∀ e ∈ T, ¬ e.IsDiag := by
      intro e he hdiag
      induction e with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hdiag
        subst hdiag
        apply hT.2
        refine ⟨a, .cons s(a, a) rfl (.nil _), ⟨?_, ?_, ?_⟩, ?_⟩
        · simp [CombOpt.SpanningTree.Graph.Walk.edges]
        · simp [CombOpt.SpanningTree.Graph.Walk.support]
        · simp [CombOpt.SpanningTree.Graph.Walk.edges]
        · intro e' he'
          simp [CombOpt.SpanningTree.Graph.Walk.edges] at he'
          rw [he']; exact he
    have hTA : T ⊆ A := by
      intro e he
      have hnd := hnoloop e he
      induction e with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hnd
        fin_cases a <;> fin_cases b <;> simp_all [hA] <;> decide
    have hTcard := (isSpanningTree_iff_card _ T hT.1).mp hT
    rw [Fintype.card_fin] at hTcard
    have hcard2 : T.card = 2 := by omega
    have hAcard : A.card = 3 := by decide
    have hsd : (A \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTA, hAcard, hcard2]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsd
    have heA : e ∈ A := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self e)).1
    have hsplit := Finset.sum_sdiff hTA (f := DoublingMST.edgeCost d)
    rw [he, Finset.sum_singleton, hAw] at hsplit
    have hemx : DoublingMST.edgeCost d e ≤ mx := by
      simp only [hA, Finset.mem_insert, Finset.mem_singleton] at heA
      rcases heA with rfl | rfl | rfl <;> rw [hcmk] <;> simp [hmx]
    unfold DoublingMST.treeWeight
    linarith
  -- upper bound: drop the longest side
  have htree : ∀ a b c : Fin 3, (∀ u, u = a ∨ u = b ∨ u = c) → a ≠ b → b ≠ c → a ≠ c →
      DoublingMST.mstWeight d ≤ d a b + d b c := by
    intro a b c hcov hab hbc hac
    set T : Finset (Sym2 (Fin 3)) := {s(a, b), s(b, c)} with hT
    have hne : s(a, b) ≠ s(b, c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hac h1
    have hcard : (T.card : ℤ) = Fintype.card (Fin 3) - 1 := by
      rw [hT, Finset.card_pair hne]; simp
    have hsp := (isSpanningTree_iff_card _ T (path3_conn a b c hcov)).mpr hcard
    have hw : DoublingMST.treeWeight d T = d a b + d b c := by
      unfold DoublingMST.treeWeight
      rw [hT, Finset.sum_pair hne, hcmk, hcmk]
    rw [← hw]
    refine csInf_le ⟨0, ?_⟩ ⟨T, hsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  have s01 := hd.2.1 0 1
  have s12 := hd.2.1 1 2
  have s20 := hd.2.1 2 0
  have hcov : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have hup : DoublingMST.mstWeight d ≤ P - mx := by
    have t1 := htree 2 0 1 (by intro u; fin_cases u <;> simp) (by decide) (by decide) (by decide)
    have t2 := htree 0 1 2 hcov (by decide) (by decide) (by decide)
    have t3 := htree 1 2 0 (by intro u; fin_cases u <;> simp) (by decide) (by decide) (by decide)
    rcases le_total (d 0 1) (max (d 1 2) (d 2 0)) with h | h
    · rcases le_total (d 1 2) (d 2 0) with h' | h'
      · rw [hmx, max_eq_right h, max_eq_right h']; linarith
      · rw [hmx, max_eq_right h, max_eq_left h']; linarith
    · rw [hmx, max_eq_left h]; linarith
  have hT0 : (DoublingMST.completeGraph 3).IsSpanningTree {s(0, 1), s(1, 2)} :=
    (isSpanningTree_iff_card _ _ (path3_conn 0 1 2 hcov)).mpr (by decide)
  apply le_antisymm hup
  unfold DoublingMST.mstWeight
  refine le_csInf ⟨_, _, hT0, rfl⟩ ?_
  rintro w ⟨T, hT, rfl⟩
  exact hlow T hT
