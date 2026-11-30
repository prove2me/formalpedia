-- Prove2me | solution 1 for GaussianLipConcen.linear_growth_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:25.873902+00:00
-- url     : https://prove2.me/submissions/89d8962f-09f9-4a88-b778-8670dc557925

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_67.hex_67.Thm_GaussianLipConcen_lipschitzE_integrable
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0} :
    Integrable (fun x : 𝔼 => |f 0| + L * Real.sqrt n + L * ‖x‖)
      (stdGaussianE n) := by
  have h_const : Integrable (fun _ : 𝔼 => |f 0| + L * Real.sqrt n) (stdGaussianE n) :=
    integrable_const _
  have h_norm : Integrable (fun x : 𝔼 => L * ‖x‖) (stdGaussianE n) := by
    -- ‖·‖ is 1-Lipschitz, and Lipschitz functions are integrable under stdGaussianE
    have h_lip : LipschitzWith (Real.toNNReal 1) (fun x : 𝔼 => ‖x‖) := by
      simp only [Real.toNNReal_one]
      exact lipschitzWith_one_norm
    have h_int := lipschitzE_integrable (by norm_num : (0 : ℝ) ≤ 1) h_lip
    exact h_int.const_mul L
  exact h_const.add h_norm
end GaussianLipConcen
