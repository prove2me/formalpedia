-- Prove2me | solution 2 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.quot_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:19:46.207483+00:00
-- url     : https://prove2.me/submissions/f196293d-7fe2-4483-906a-8201795663dc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
