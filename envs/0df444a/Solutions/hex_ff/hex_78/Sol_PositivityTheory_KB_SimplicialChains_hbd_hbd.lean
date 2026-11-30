-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_hbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:02.234201+00:00
-- url     : https://prove2.me/submissions/2db69f8b-7d44-42f8-afdc-ae99e966769f

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_e8.hex_e0.Thm_PositivityTheory_KB_SimplicialChains_cone_single
import Theorems.hex_58.hex_93.Thm_PositivityTheory_KB_SimplicialChains_hbd_cone_zero
import Theorems.hex_6a.hex_71.Thm_PositivityTheory_KB_SimplicialChains_hbd_cone_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (n : ℕ) (c : HC X (n + 2)) : hbd X n (hbd X (n + 1) c) = 0 := by
  induction n with
  | zero =>
    refine eq_of_single (hbd X 0 ∘ₗ hbd X 1) 0 (fun t => ?_) c
    rw [← Fin.cons_self_tail t, ← cone_single]
    simp only [LinearMap.comp_apply, hbd_cone_succ, map_sub, hbd_cone_zero, sub_self,
      LinearMap.zero_apply]
  | succ n ih =>
    refine eq_of_single (hbd X (n + 1) ∘ₗ hbd X (n + 2)) 0 (fun t => ?_) c
    rw [← Fin.cons_self_tail t, ← cone_single]
    simp only [LinearMap.comp_apply, hbd_cone_succ, map_sub, ih, map_zero, sub_zero, sub_self,
      LinearMap.zero_apply]
end PositivityTheory.KB.SimplicialChains
