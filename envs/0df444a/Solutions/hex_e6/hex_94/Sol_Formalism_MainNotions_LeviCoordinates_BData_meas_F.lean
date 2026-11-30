-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.meas_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:28.299351+00:00
-- url     : https://prove2.me/submissions/3fad6d12-f323-403d-b52d-f4959c392491

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
import Theorems.hex_f0.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_BData_idempotent_translate_measurable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) {x : Mat X.k X.r}
    (hx : x ∈ X.G) (g : Mat X.k X.r) :
    AEStronglyMeasurable (fun y => X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)) X.μG :=
  (idempotent_translate_measurable hX g).smul (meas_Φ hX hχ hx)
end Formalism.MainNotions.LeviCoordinates.BData
