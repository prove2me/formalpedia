-- Prove2me | solution 3 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.quot_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:55.522926+00:00
-- url     : https://prove2.me/submissions/d8ac2ef8-f748-48f1-b202-46d68d11370a

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
theorem solution (F : GMod B R k) (s : R) (d : Deg k) :
    (F.shift d).quot s = (F.quot s).shift d := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold F.shift; try unfold quot; try unfold F.quot; first | rfl | ring | abel | norm_num | simp_all | grind)
