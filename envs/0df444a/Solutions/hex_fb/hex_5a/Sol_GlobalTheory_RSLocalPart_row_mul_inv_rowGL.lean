-- Prove2me | solution 1 for GlobalTheory.RSLocalPart.row_mul_inv_rowGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:18:40.978597+00:00
-- url     : https://prove2.me/submissions/f8014f30-4b3d-43b5-9806-3a66a24ce6a8

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_c4.hex_7a.Thm_GlobalTheory_RSTheta_single_vecMul_rowGL
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.RSLocalPart
theorem _root_.solution {R : Type} [CommRing R] {ℓ : Fin a} (k : GL (Fin a) R) (h : IsUnit (k.val ℓ ℓ)) (j : Fin a) :
    (k * (rowGL ℓ (k.val ℓ))⁻¹).val ℓ j = if j = ℓ then 1 else 0 := by
  have h1 := single_vecMul_rowGL (ℓ := ℓ) (y := k.val ℓ) h
  have h2 : Pi.single ℓ 1 ᵥ* (k * (rowGL ℓ (k.val ℓ))⁻¹).val = Pi.single ℓ 1 := by
    rw [Units.val_mul, ← vecMul_vecMul, single_one_vecMul]
    conv_lhs => enter [1]; rw [show k.val.row ℓ = k.val ℓ from rfl, ← h1]
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  rw [single_one_vecMul] at h2
  exact (congrFun h2 j).trans (Pi.single_apply _ _ _)
end GlobalTheory.RSLocalPart
