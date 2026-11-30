-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.integral_normF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:49.649979+00:00
-- url     : https://prove2.me/submissions/46b351c2-e8ba-48ed-8c88-7ef43e87b43c

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_e6.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_F
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_fe.hex_94.Thm_Formalism_MainNotions_LeviCoordinates_BData_mp_left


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
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ)
    {x g : Mat X.k X.r} (hx : x ∈ X.G) (hg : g ∈ X.G) :
    ∫ y, ‖X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)‖ ∂X.μG =
      ∫ y, ‖X.e (Matrix.of y) • X.Φ B χ (x * g * Matrix.of y)‖ ∂X.μG := by
  rw [← integral_congr_ae ((subst hX B χ x hg).mono fun y hy => congrArg norm hy)]
  have hmp := mp_left hX hg
  have hm : AEStronglyMeasurable (fun y => ‖X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)‖)
      (X.μG.map (Formalism.QuantumDeterminants.lmulM g)) := by rw [hmp.map_eq]; exact (meas_F hX hχ hx g).norm
  have := integral_map hmp.measurable.aemeasurable hm
  rw [hmp.map_eq] at this
  exact this
end Formalism.MainNotions.LeviCoordinates.BData
