-- Prove2me | solution 1 for SPGT.S58.appearance_edge_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:38.069335+00:00
-- url     : https://prove2.me/submissions/0eb60b88-a5ff-449a-b3f5-c55bf3856a80

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) : J.edgeSet.ncard ≤ Fintype.card V := by
  classical
  obtain ⟨h1, h2, -, -, -⟩ := hR
  have key : ∀ e ∈ J.edgeSet, J.Adj e.out.1 e.out.2 ∧ s(e.out.1, e.out.2) = e := by
    intro e he
    have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
    refine ⟨?_, hq⟩
    rw [← hq] at he
    exact he
  by_cases hV : IsEmpty V
  · have : J.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨hadj, -⟩ := key e he
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h1 _ _ hadj).1.1
      exact hV.elim x
    rw [this, Set.ncard_empty]; exact Nat.zero_le _
  have : Nonempty V := not_isEmpty_iff.mp hV
  have : Inhabited V := Classical.inhabited_of_nonempty this
  let f : Sym2 W → V := fun e => (R e.out.1 e.out.2).headI
  have hmem : ∀ e ∈ J.edgeSet, f e ∈ R e.out.1 e.out.2 := by
    intro e he
    have hl := (h1 _ _ (key e he).1).1.1
    show (R e.out.1 e.out.2).headI ∈ R e.out.1 e.out.2
    generalize R e.out.1 e.out.2 = l at hl ⊢
    cases l with
    | nil => exact absurd rfl hl
    | cons x t => simp
  calc J.edgeSet.ncard ≤ (Set.univ : Set V).ncard := by
        refine Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) ?_
        intro e he e' he' hff
        by_contra hne
        have hk := key e he
        have hk' := key e' he'
        apply h2 _ _ _ _ hk.1 hk'.1 (by rw [hk.2, hk'.2]; exact hne) (f e) (hmem e he)
        rw [hff]; exact hmem e' he'
    _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
