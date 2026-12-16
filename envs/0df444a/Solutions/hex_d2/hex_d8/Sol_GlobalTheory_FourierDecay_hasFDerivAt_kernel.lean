-- Prove2me | solution 1 for GlobalTheory.FourierDecay.hasFDerivAt_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:32:08.812482+00:00
-- url     : https://prove2.me/submissions/ef4ced08-178b-4086-b00e-d7c01364d16a

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_14.hex_5a.Thm_GlobalTheory_ConstTermSmooth_Good_hasFDerivAt
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
noncomputable section
open Real Complex
open scoped FourierTransform
open GlobalTheory GlobalTheory.FourierDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace GlobalTheory.FourierDecay
theorem _root_.solution (u x : Fin n → Cinf E) :
    HasFDerivAt (fun y => (𝐞 (-pairL u y) : ℂ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * π * I * 𝐞 (-pairL u x))).comp (-pairL u)) x :=
  by
    have h1 := (Real.hasDerivAt_fourierChar (-pairL u x)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => -pairL u y) (-pairL u) x := (pairL u).hasFDerivAt.neg
    exact h1.comp x h2
end GlobalTheory.FourierDecay
