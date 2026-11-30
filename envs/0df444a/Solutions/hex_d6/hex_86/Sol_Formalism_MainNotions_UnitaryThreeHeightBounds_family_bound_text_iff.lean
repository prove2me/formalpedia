-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.family_bound_text_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:54:26.62208+00:00
-- url     : https://prove2.me/submissions/43c00fe9-18d2-43bf-85db-bfab0d481116

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (VF : ∀ x (i : Fm.Ix x), VData (Fm.D x i))
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
theorem _root_.solution (C₁ C₂ : ℝ) : FamilyFreeExponentBound Fm VF C₁ C₂ 6 18 7 ↔ OrbitValuationBound Fm VF C₁ C₂ := Iff.rfl
end Formalism.MainNotions.UnitaryThreeHeightBounds
