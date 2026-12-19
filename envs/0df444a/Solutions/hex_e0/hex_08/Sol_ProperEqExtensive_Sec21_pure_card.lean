-- Prove2me | solution 1 for ProperEqExtensive.Sec21.pure_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:09.36762+00:00
-- url     : https://prove2.me/submissions/a1b9f1e2-6b10-4ba8-b13f-6b1c3d7ab0a3

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_c8.hex_bb.Thm_ProperEqExtensive_Sec4_pureThrough_nonempty


namespace ProperEqExtensive.Sec21

open ProperEqExtensive

open Classical in
theorem pure_card' (T : TFDP) : 0 < T.pure.card ∧ T.pure.card ≤ 2 ^ T.m := by
  constructor
  · obtain ⟨s, hs⟩ := Sec4.pureThrough_nonempty T T.root
    exact Finset.card_pos.2 ⟨s, (Finset.mem_filter.1 hs).1⟩
  · unfold TFDP.pure
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) : 0 < T.pure.card ∧ T.pure.card ≤ 2 ^ T.m :=
  ProperEqExtensive.Sec21.pure_card' T
