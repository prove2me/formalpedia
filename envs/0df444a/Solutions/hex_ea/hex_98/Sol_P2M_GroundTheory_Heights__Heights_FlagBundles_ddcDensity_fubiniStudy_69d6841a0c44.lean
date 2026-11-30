-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_ddcDensity_fubiniStudy_69d6841a0c44
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:04.425705+00:00
-- url     : https://prove2.me/submissions/386cdcbb-45ef-4383-8e5e-b544d3a98288

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_19.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
import Theorems.hex_ce.hex_98.Thm_P2M_GroundTheory_Heights__Heights_CP_kahlerPotential_eq_1c62eb982a5a
import Theorems.hex_df.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a
import Theorems.hex_31.hex_20.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_logPot_749302c8602b
import Theorems.hex_94.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_wirtingerBar_logPot_84a323c96053
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (z : ℂ) :
    ddcDensity (fun w => (1 / 2) * Real.log (1 + ‖w‖ ^ 2)) z =
      Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2 := by
  have hS : ∀ u : Fin 1 → ℂ, normSqSum u = ‖u 0‖ ^ 2 := fun u => by simp [normSqSum]
  set G : (Fin 1 → ℂ) → ℂ := fun u => ((Real.log (1 + normSqSum u) : ℝ) : ℂ) with hG
  have hF : (fun u : Fin 1 → ℂ => (((1 / 2) * Real.log (1 + ‖u 0‖ ^ 2) : ℝ) : ℂ)) =
      fun u => (1 / 2 : ℂ) * G u := by
    funext u; simp only [hG, hS]; push_cast; ring
  set H : (Fin 1 → ℂ) → ℂ := fun u => (1 + normSqSum u)⁻¹ • u 0 with hH
  have hbar : (fun w => wirtingerBar (fun u : Fin 1 → ℂ =>
      (((1 / 2) * Real.log (1 + ‖u 0‖ ^ 2) : ℝ) : ℂ)) 0 w) = fun w => (1 / 2 : ℂ) * H w := by
    funext w
    have h0 := wirtingerBar_logPot (0 : Fin 1) w
    rw [wirtingerBar] at h0 ⊢
    rw [hF, fderiv_const_mul (hasFDerivAt_logPot w).differentiableAt]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [hH, Complex.real_smul]
    rw [← h0]
    ring
  have hch := CP.chernCoeff_apply (N := 1) 0 (fun _ => z) 0 0
  have hpot : (fun w => wirtingerBar (fun u => ((CP.kahlerPotential 0 u : ℝ) : ℂ)) 0 w) = H := by
    funext w
    simp only [CP.kahlerPotential_eq, hH, Complex.real_smul]
    exact wirtingerBar_logPot 0 w
  rw [CP.chernCoeff, Matrix.of_apply, hpot] at hch
  have hHd : DifferentiableAt ℝ H (fun _ => z) := (hasFDerivAt_coordDiv 0 _).differentiableAt
  have hW : wirtinger (fun w => (1 / 2 : ℂ) * H w) 0 (fun _ => z) =
      (1 / 2 : ℂ) * wirtinger H 0 (fun _ => z) := by
    rw [wirtinger, wirtinger, fderiv_const_mul hHd]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  unfold ddcDensity
  rw [hbar, hW]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hSz : normSqSum (fun _ : Fin 1 => z) = ‖z‖ ^ 2 := hS _
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hWv : wirtinger H 0 (fun _ => z) = (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) := by
    have hc : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      have : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [hSz, Matrix.one_apply_eq, Complex.conj_mul'] at hch
    have hne : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    apply mul_left_cancel₀ hc
    rw [hch]
    push_cast
    field_simp
    ring
  rw [hWv]
  have : ((1 / 2 : ℂ) * ((((1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)).re =
      (1 / 2) * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (1 / 2 : ℂ) * ((((1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) =
      (((1 / 2) * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [this]
  field_simp
end GroundTheory.Heights₂.Heights.FlagBundles
