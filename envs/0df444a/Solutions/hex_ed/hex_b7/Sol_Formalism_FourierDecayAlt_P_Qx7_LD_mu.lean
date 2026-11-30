-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.LD_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:14.849056+00:00
-- url     : https://prove2.me/submissions/c4748cc3-9653-4a60-abf7-36490acfcadc

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d2.hex_e1.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_zpow
import Theorems.hex_45.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_norm
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution (β : ℂ) (n : ℤ) (s s' : ℕ) {c : ℂ} (hc : c ≠ 0) :
    LD (mu β n s s') c (β + n - s) (β - s') := by
  have h1 := ((LD_norm β hc).mul (LD_zpow n hc)).mul (LD_zpow (-(s : ℤ)) hc)
  have h2 := h1.mul (LD_zpow (-(s' : ℤ)) hc).star
  have e : (fun x : ℂ => ((‖x‖ : ℝ) : ℂ) ^ (2 * β) * x ^ n * x ^ (-(s : ℤ)) * star (x ^ (-(s' : ℤ)))) = mu β n s s' := by
    funext x
    simp [mu, _root_.zpow_neg, star_inv₀]
  rw [e] at h2
  have eA : β + (n : ℂ) + ((-(s : ℤ) : ℤ) : ℂ) + star (0 : ℂ) = β + n - s := by push_cast; simp; ring
  have eB : β + 0 + 0 + star (((-(s' : ℤ) : ℤ) : ℂ)) = β - s' := by push_cast; simp; ring
  rw [eA, eB] at h2
  exact h2
end Formalism.FourierDecayAlt.P.Qx7
