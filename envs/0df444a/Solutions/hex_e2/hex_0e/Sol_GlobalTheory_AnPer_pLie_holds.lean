-- Prove2me | solution 1 for GlobalTheory.AnPer.pLie_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:33.670715+00:00
-- url     : https://prove2.me/submissions/3e237046-bcfb-4f7b-93f3-4f5beccd3789

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsSeparatedOfAffineBaseStatement
import Definitions.hex_8d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallChartPairAlongLinearMapStatement
import Definitions.hex_5b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticChartsRealizationOfAffineStatement
import Definitions.hex_2e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderJetAlgHomStatement
import Definitions.hex_53.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentOfUniformisationJetStatement
import Definitions.hex_a7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalBoundOfPeriodClassStatement
import Definitions.hex_bc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOnTangentEqDerivativeBoundingFunctionStatement
import Definitions.hex_a7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivEqFderivZeroOfConstDifferences
import Definitions.hex_fb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLattice
import Theorems.hex_24.hex_25.Thm_GlobalTheory_AnPer_Hol_fn_algebraMap
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_T_abelianScheme_isSeparated_of_affine_base
import Theorems.hex_3a.hex_b9.Thm_GlobalTheory_T_exists_analyticChartsRealization_of_affine
import Theorems.hex_15.hex_51.Thm_GlobalTheory_T_exists_firstOrderJet_algHom
import Theorems.hex_d2.hex_49.Thm_GlobalTheory_T_exists_global_bound_of_period_class
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_T_exists_small_chart_pair_along_linear_map
import Theorems.hex_f3.hex_0f.Thm_GlobalTheory_T_exists_tangent_of_uniformisation_jet
import Theorems.hex_98.hex_01.Thm_GlobalTheory_T_form_on_tangent_eq_derivative_bounding_function
import Theorems.hex_69.hex_0b.Thm_GlobalTheory_fderiv_zero_eq_of_const_differences
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer
namespace GlobalTheory.AnPer
theorem _root_.solution : PLie := by
  intro A _ g hA _ L u P hP x
  have hs := GlobalTheory.T.abelianScheme_isSeparated_of_affine_base A hA
  obtain ⟨K, -, -, hK, hsm, -⟩ := GlobalTheory.T.exists_small_chart_pair_along_linear_map (fibUnif u) (fibUnif u) id analyticOnNhd_id (fun _ h ↦ h)
    LinearMap.id (AddMonoidHom.id _) (fun _ _ _ ↦ rfl)
  obtain ⟨r, hr, -⟩ := GlobalTheory.T.exists_analyticChartsRealization_of_affine (fibUnif u) hs K hsm
  obtain ⟨k, hk⟩ := hK.1 0 trivial
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.exists_firstOrderJet_algHom (K.W k) 0 hk (0, (x : Fin g → ℂ))
  obtain ⟨v, hv, ht, hd⟩ := GlobalTheory.T.exists_tangent_of_uniformisation_jet u hs (K.W k) (r.x k) (hr k)
    ((congrArg (r.x k ≫ ·) (Category.comp_id A.hom).symm).trans (r.w k)) hk x ρ hρ
  refine ⟨v, ⟨ht, fun f hf ↦ ?_⟩, hd⟩
  obtain ⟨q, G, hq, hG, hGk, hGl⟩ := GlobalTheory.T.exists_global_bound_of_period_class K hK r f _ (hP ⟨_, hf⟩ K r hr)
  rw [GlobalTheory.T.form_on_tangent_eq_derivative_bounding_function K r k 0 hk x ρ hρ v hv f _ q hq, Hol.fderiv_fn_congr _ (hGk k) hk]
  have hdG : ∀ p, DifferentiableAt ℂ G p := fun p ↦ (hG p trivial).differentiableAt
  have hi : ∀ w : Fin g → ℂ, HasFDerivAt (fun w : Fin g → ℂ ↦ ((0, w) : Tot Empty g))
      (ContinuousLinearMap.inr ℂ (Empty → ℂ) (Fin g → ℂ)) w := fun w ↦ hasFDerivAt_prodMk_right _ _
  have := GlobalTheory.fderiv_zero_eq_of_const_differences u.Λ u.full (fun w ↦ G (0, w)) (fun l ↦ P l ⟨_, hf⟩)
    (fun w ↦ (hdG _).comp w (hi w).differentiableAt)
    (fun l w ↦ (hGl l (0, w) trivial).trans (congrArg (G (0, w) + ·) (Hol.fn_algebraMap _ trivial))) x
  rw [← this]
  exact congrArg (fun D : (Fin g → ℂ) →L[ℂ] ℂ ↦ D x) ((hdG (0, 0)).hasFDerivAt.comp (0 : Fin g → ℂ) (hi 0)).fderiv
end GlobalTheory.AnPer
