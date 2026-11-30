-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.fderiv_wirt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:09:05.557438+00:00
-- url     : https://prove2.me/submissions/e599958f-f03e-4a87-b84b-d8e60b1b3b61

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (f : ℂ → ℂ) (w v : ℂ) :
    fderiv ℝ f w v = dZ f w * v + dZb f w * star v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hs : star v = (v.re : ℂ) - (v.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hv2 : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have e : dZ f w * v + dZb f w * star v =
      dZ f w * ((v.re : ℂ) + (v.im : ℂ) * Complex.I) + dZb f w * ((v.re : ℂ) - (v.im : ℂ) * Complex.I) := by
    rw [← hv2, ← hs]
  rw [e]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [dZ, dZb, Complex.real_smul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((v.im : ℂ) * fderiv ℝ f w Complex.I) * hI
end Formalism.FourierDecayAlt.P.NFx4
