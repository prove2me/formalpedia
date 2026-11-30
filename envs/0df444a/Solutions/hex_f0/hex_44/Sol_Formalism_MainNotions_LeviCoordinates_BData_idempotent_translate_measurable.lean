-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.idempotent_translate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:14:42.304229+00:00
-- url     : https://prove2.me/submissions/1b476976-132b-42ea-9a65-950cde69a13a

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_94.hex_d0.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_orbit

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
theorem _root_.solution (hX : X.Hyp) (g : Mat X.k X.r) : AEStronglyMeasurable (fun y => X.E2 g (Matrix.of y)) X.μG := by
  unfold E2
  refine AEStronglyMeasurable.const_mul ?_ _
  exact Complex.continuous_conj.comp_aestronglyMeasurable (aestronglyMeasurable_const.inner (meas_orbit hX X.w))
end Formalism.MainNotions.LeviCoordinates.BData
