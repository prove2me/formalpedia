-- Prove2me | solution 1 for P2M_Formalism_MainNotions_V_Pf_V2_Calc_E1_f_gr__6e9b12fa7aa5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:08:46.588352+00:00
-- url     : https://prove2.me/submissions/17fb3d05-7110-4197-8306-b03224164f33

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution : ∀ m, ∀ x ∈ F'.gr m, S.f x ∈ F.gr m := by
  intro m x hx
  rw [S.f_gr] at hx
  exact hx
end Formalism.MainNotions.V.Pf.V2.Calc.E1
