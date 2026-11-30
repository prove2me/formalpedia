-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.tr_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:06.253753+00:00
-- url     : https://prove2.me/submissions/3c14bd48-53a7-4a4c-80ed-8ec504689bf2

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_33.hex_20.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_add_left
import Theorems.hex_38.hex_6d.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_smul_left
import Theorems.hex_bc.hex_38.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_conj
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ)) (hH : Hm.IsHermitian) {m : ℕ} (hm : 1 ≤ m)
    {θ : (Fin g → ℂ) → ℂ} (χ : Λ → ℂ)
    (hθ : ∀ (l : Λ) w, θ (w + l) =
      χ l * cexp (Real.pi * hh Hm w l + Real.pi / 2 * hh Hm l l) * θ w)
    (r w : Fin g → ℂ) (l : Λ) :
    tr Hm m θ r (w + (m : ℂ)⁻¹ • (l : Fin g → ℂ)) =
      (χ l * cexp (Real.pi * m * hh Hm w l + Real.pi / 2 * hh Hm l l)) *
        psi Hm Λ r (Multiplicative.ofAdd l) * tr Hm m θ r w := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have e1 : r + (m : ℂ) • (w + (m : ℂ)⁻¹ • (l : Fin g → ℂ)) = (r + (m : ℂ) • w) + l := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hmc, one_smul, add_assoc]
  have e2 : hh Hm r l - hh Hm l r = 2 * I * (hh Hm r l).im := by
    rw [← hh_conj hH r l, star_def, Complex.sub_conj]
    push_cast
    ring
  simp only [tr, psi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [e1, hθ, hh_add_left, hh_add_left, hh_smul_left, hh_smul_left]
  have e3 : cexp (Real.pi * (hh Hm r l + m * hh Hm w l) + Real.pi / 2 * hh Hm l l) *
      cexp (-(Real.pi * m * (hh Hm w r + (m : ℂ)⁻¹ * hh Hm l r))) =
      cexp (Real.pi * m * hh Hm w l + Real.pi / 2 * hh Hm l l) *
        cexp (2 * Real.pi * I * (hh Hm r l).im) * cexp (-(Real.pi * m * hh Hm w r)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have e4 : (m : ℂ) * ((m : ℂ)⁻¹ * hh Hm l r) = hh Hm l r := mul_inv_cancel_left₀ hmc _
    linear_combination (Real.pi : ℂ) * e2 - (Real.pi : ℂ) * e4
  linear_combination (χ l * θ (r + (m : ℂ) • w)) * e3
end GlobalTheory.CompanionTheory.ThetaSpan
