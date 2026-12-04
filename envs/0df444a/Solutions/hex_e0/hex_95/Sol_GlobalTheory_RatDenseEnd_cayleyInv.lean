-- Prove2me | solution 1 for GlobalTheory.RatDenseEnd.cayleyInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:21.345835+00:00
-- url     : https://prove2.me/submissions/4d1b672b-7cf5-497b-8c6d-246886a5f2dd

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd
namespace GlobalTheory.RatDenseEnd
theorem _root_.solution {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : (1 + X).det ≠ 0) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, (1 - Y).det ≠ 0 ∧ (1 + Y) * (1 - Y)⁻¹ = X := by
  set A := 1 + X with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hX
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have h2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  have e1 : (1 : Matrix (Fin n) (Fin n) ℂ) - (X - 1) * A⁻¹ = (2 : ℂ) • A⁻¹ := by
    have : (1 : Matrix (Fin n) (Fin n) ℂ) - (X - 1) * A⁻¹ = (A - (X - 1)) * A⁻¹ := by conv_rhs => rw [Matrix.sub_mul, h1]
    rw [this, show A - (X - 1) = 1 + 1 by rw [hA]; abel, Matrix.add_mul, Matrix.one_mul, two_smul]
  have hdi : A⁻¹.det ≠ 0 := by
    exact (Matrix.isUnit_nonsing_inv_det A hu).ne_zero
  refine ⟨(X - 1) * A⁻¹, ?_, ?_⟩
  · rw [e1, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hdi
  · have hinv : ((2 : ℂ) • A⁻¹)⁻¹ = (2 : ℂ)⁻¹ • A := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [e1, hinv, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one, hA]
    rw [show (1 + X + (X - 1) : Matrix (Fin n) (Fin n) ℂ) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
end GlobalTheory.RatDenseEnd
