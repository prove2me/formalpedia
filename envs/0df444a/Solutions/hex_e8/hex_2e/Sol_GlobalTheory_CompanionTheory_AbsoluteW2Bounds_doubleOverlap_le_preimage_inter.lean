-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AbsoluteW2Bounds.doubleOverlap_le_preimage_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:35.533364+00:00
-- url     : https://prove2.me/submissions/bc2b1cd6-49b7-4774-8947-11c57afc5aa5

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_ef.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminormStatement
import Definitions.hex_18.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLeStatement
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegralStatement
import Definitions.hex_61.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPowStatement
import Definitions.hex_f6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecompositionStatement
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnitsStatement
import Definitions.hex_0c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecayStatement
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Theorems.hex_a1.hex_b8.Thm_GlobalTheory_CompanionTheory_AbsoluteW2Bounds_pS_nonneg
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_nonneg
import Theorems.hex_75.hex_f7.Thm_GlobalTheory_T_norm_whittakerGL2_le_integral
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbsoluteW2Bounds
namespace GlobalTheory.CompanionTheory.AbsoluteW2Bounds
theorem _root_.solution {C1 c e : ℝ} {N : ℕ} (hC1 : 0 ≤ C1) (hc : 0 ≤ c)
    (b1 : ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ), ‖sF f x ξ‖ ≤ C1 * pS N f * (dd x * dd ξ))
    (b5 : ∀ A D : ℂ, A ≠ 0 → D ≠ 0 →
      Integrable (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) ∧
      ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤ c * (‖A‖ / ‖D‖) ^ (-e))
    (k : ℕ) (f f' : SchwartzMap (Fin 2 → ℂ) ℂ) (κ : Matrix (Fin 2) (Fin 2) ℂ) (A B D : ℂ)
    (hA : A ≠ 0) (hD : D ≠ 0) (hκ : ‖κ.det‖ = 1) (hf : ∀ v, f' v = f (Matrix.vecMul v κ)) :
    ‖W2 k f (!![A, B; 0, D] * κ)‖ ≤ C1 * pS N f' * c * (‖A‖ / ‖D‖) ^ (1 - e) := by
  have hP : 0 ≤ pS N f' := pS_nonneg N f'
  have hr : 0 < ‖A‖ / ‖D‖ := div_pos (norm_pos_iff.2 hA) (norm_pos_iff.2 hD)
  obtain ⟨i5, l5⟩ := b5 A D hA hD
  have h3 := GlobalTheory.T.norm_whittakerGL2_le_integral k f f' κ A B D hA hD hκ hf
  have hint : ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * D)⁻¹‖ ≤
      C1 * pS N f' * ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
      (i5.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
    have := b1 f' (t * A) (t * D)⁻¹
    have h0 : 0 ≤ (‖t‖ ^ 2)⁻¹ := by positivity
    calc (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * D)⁻¹‖
        ≤ (‖t‖ ^ 2)⁻¹ * (C1 * pS N f' * (dd (t * A) * dd (t * D)⁻¹)) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have hmul : 0 ≤ C1 * pS N f' := mul_nonneg hC1 hP
  calc ‖W2 k f (!![A, B; 0, D] * κ)‖
      ≤ ‖A‖ * ‖D‖⁻¹ * (C1 * pS N f' * (c * (‖A‖ / ‖D‖) ^ (-e))) := by
        refine h3.trans (mul_le_mul_of_nonneg_left (hint.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left l5 hmul
    _ = C1 * pS N f' * c * ((‖A‖ / ‖D‖) * (‖A‖ / ‖D‖) ^ (-e)) := by
        rw [div_eq_mul_inv ‖A‖ ‖D‖]; ring
    _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
end GlobalTheory.CompanionTheory.AbsoluteW2Bounds
