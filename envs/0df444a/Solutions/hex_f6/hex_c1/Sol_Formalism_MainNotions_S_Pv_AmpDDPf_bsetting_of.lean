-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.bsetting_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:36:33.925129+00:00
-- url     : https://prove2.me/submissions/6f749c07-4c2b-4fc9-a3b0-e4191b0be6d1

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_39.hex_57.Thm_Formalism_FourierDecayAlt_P_setting_with_prescribed_data_exists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z ∧ 0 < Tz k r z)
    (hz' : inWb k r z' ∧ 0 < Tz k r z') :
    ∃ D : Formalism.FourierDecayAlt.B.RealPlaceData k r ℂ ℂ, D.z = z ∧ D.z' = z' := by
  obtain ⟨D, h1, h2, -, -, -⟩ := Formalism.FourierDecayAlt.P.setting_with_prescribed_data_exists k r ℂ ℂ z z'
    (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => ContinuousLinearMap.id ℂ ℂ) hk hz.1 hz'.1 hz.2 hz'.2
    ⟨rfl, fun _ _ _ _ => rfl⟩ ⟨rfl, fun _ _ _ _ => rfl⟩ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    continuousOn_const continuousOn_const
  exact ⟨D, h1, h2⟩
end Formalism.MainNotions.S.Pv.AmpDDPf
