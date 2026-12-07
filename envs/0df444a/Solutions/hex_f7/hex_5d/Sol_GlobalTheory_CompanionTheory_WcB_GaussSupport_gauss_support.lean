-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcB.GaussSupport.gauss_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:39.369287+00:00
-- url     : https://prove2.me/submissions/1d4f56b9-3dc3-45a0-a4dd-ee69bfba34cc

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_9d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasurability
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4b.hex_84.Thm_GlobalTheory_CompanionTheory_GJTwo_WhitBound_modulus_add_le_max
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_CompanionTheory_GJTwo_WhitBound_modulus_neg_le
import Theorems.hex_c2.hex_c2.Thm_GlobalTheory_CompanionTheory_LFCoords_modulus_add_le_max
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e2.hex_a2.Thm_GlobalTheory_T_weil_whittaker_bound_quadratic_extension
import Theorems.hex_34.hex_43.Thm_GlobalTheory_T_weil_whittaker_support_quadratic_extension
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_28.hex_1b.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_conj
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7f.hex_aa.Thm_GroundTheory_LocalField_continuous_modulus
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB GlobalTheory.CompanionTheory.WcB.GaussSupport
namespace GlobalTheory.CompanionTheory.WcB.GaussSupport
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → χ ≠ 1 → ∀ σ : E ≃ₐ[F] E, σ ≠ AlgEquiv.refl → ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : E → ℂ), IsLocallyConstant Φ → HasCompactSupport Φ → ∃ R : ℝ, ∀ (κ : F) (ξ : E), gaussI χ μ Φ κ ξ ≠ 0 → (modulus ξ : ℝ) ≤ R * max 1 ((modulus κ : ℝ) ^ 2) := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ χ hχ hχ1 σ hσ μ _ Φ hΦ hc
  obtain ⟨C, hC0, hC⟩ := GlobalTheory.T.weil_whittaker_support_quadratic_extension F E χ hχ hχ1 Φ hΦ hc
  have hcont : Continuous fun u : E => (modulus u : ℝ) :=
    NNReal.continuous_coe.comp continuous_modulus
  obtain ⟨R₀, hR₀⟩ := (hc.isCompact.image hcont).bddAbove
  have hσm : ∀ u : E, modulus (σ u) = modulus u := by
    intro u
    rcases GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.eq_one_or_eq_conj (K := F) (E := E) σ with h | h
    · exact absurd h hσ
    · rw [h]; exact GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.modulus_conj (K := F) u
  refine ⟨max R₀ C, fun κ ξ hne => ?_⟩
  obtain ⟨M, hMc, hMo, hM1, hM2, hM3⟩ := hC κ
  have hI := GlobalTheory.T.weil_whittaker_bound_quadratic_extension F E χ hχ σ hσ μ Φ hΦ hc κ ξ M hMc hMo hM1 hM2
  have hex : ∃ u : E, (∀ r ∈ M, χ (Algebra.trace F E ((algebraMap F E κ * σ u - ξ) * r)) = 1) ∧
      Φ u ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    rw [hI]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [hcon u hu, mul_zero]
  obtain ⟨u, hu, hΦu⟩ := hex
  have b1 : (modulus u : ℝ) ≤ R₀ := hR₀ ⟨u, subset_tsupport _ hΦu, rfl⟩
  have b2 := hM3 _ hu
  have b3 : modulus (algebraMap F E κ * σ u) = modulus κ ^ 2 * modulus u := by
    rw [modulus_mul, GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.modulus_algebraMap (K := F), hσm]
  have b4 : modulus ξ ≤ max (modulus (algebraMap F E κ * σ u))
      (modulus (algebraMap F E κ * σ u - ξ)) := by
    have e : ξ = algebraMap F E κ * σ u + -(algebraMap F E κ * σ u - ξ) := by ring
    calc modulus ξ = modulus (algebraMap F E κ * σ u + -(algebraMap F E κ * σ u - ξ)) := by
          rw [← e]
      _ ≤ _ := GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_add_le_max _ _
      _ ≤ _ := max_le_max le_rfl (GlobalTheory.CompanionTheory.GJTwo.WhitBound.modulus_neg_le _)
  have b5 : (modulus ξ : ℝ) ≤ max ((modulus κ : ℝ) ^ 2 * (modulus u : ℝ))
      (modulus (algebraMap F E κ * σ u - ξ) : ℝ) := by
    rw [b3] at b4
    exact_mod_cast b4
  have hm : (0 : ℝ) ≤ (modulus κ : ℝ) := NNReal.coe_nonneg _
  have hT : 0 < max R₀ C := lt_max_of_lt_right hC0
  have hmax : max 1 (modulus κ : ℝ) ≤ max 1 ((modulus κ : ℝ) ^ 2) := by
    rcases le_total (modulus κ : ℝ) 1 with h | h
    · exact max_le (le_max_left _ _) (h.trans (le_max_left _ _))
    · exact max_le (le_max_left _ _) (le_max_of_le_right (by nlinarith))
  refine b5.trans (max_le ?_ ?_)
  · calc (modulus κ : ℝ) ^ 2 * (modulus u : ℝ)
        ≤ max 1 ((modulus κ : ℝ) ^ 2) * max R₀ C :=
          mul_le_mul (le_max_right _ _) (b1.trans (le_max_left _ _)) (NNReal.coe_nonneg _)
            (by positivity)
      _ = _ := mul_comm _ _
  · calc _ ≤ C * max 1 (modulus κ : ℝ) := b2
      _ ≤ max R₀ C * max 1 ((modulus κ : ℝ) ^ 2) :=
          mul_le_mul (le_max_right _ _) hmax (by positivity) hT.le
end GlobalTheory.CompanionTheory.WcB.GaussSupport
