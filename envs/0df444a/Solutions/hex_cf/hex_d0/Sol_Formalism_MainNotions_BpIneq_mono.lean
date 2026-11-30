-- Prove2me | solution 1 for Formalism.MainNotions.BpIneq_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:27:08.509404+00:00
-- url     : https://prove2.me/submissions/e2cecdf6-34f8-45b6-9828-2ba6da50521b

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) {Cb Cb' : ℝ} (L : LocBessel D.R.k D.R.rS) (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) {b : ℝ} (γ : Point ℂ (D.R.rS + 1)) (hb : 1 ≤ b)
    (hle : Cb ≤ Cb') (h : BpIneq D Cb L f μsec b γ) : BpIneq D Cb' L f μsec b γ := by
  unfold BpIneq at h ⊢
  refine le_trans h (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hle (by positivity)))
    (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (mul_le_mul_of_nonneg_right hle (by positivity)))
    (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (Real.rpow_nonneg (by linarith) _))) le_rfl)
end Formalism.MainNotions
