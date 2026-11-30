-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.inner_integrated_toLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:47.624046+00:00
-- url     : https://prove2.me/submissions/091cbc56-ff33-4144-baa5-8519ebfa0181

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_7a.hex_65.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightRegularRep
import Theorems.hex_60.hex_b4.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_mul_rightMul_eq
import Theorems.hex_18.hex_9a.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_compactSupportToL1
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_43.hex_db.Thm_GroundTheory_Automorphic_UnitaryRep_inner_integrated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ ψ : C(RightCosetSpace Γ, ℂ)) :
    ⟪ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ ψ,
      (rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)
        (ContinuousMap.toLp 2 (quotientMeasure Γ μ) ℂ φ)⟫_ℂ =
      ∫ x, conj (ψ x) * ∫ y, quotientKernel Γ f (x, y) * φ y ∂quotientMeasure Γ μ
        ∂quotientMeasure Γ μ := by
  set ν := quotientMeasure Γ μ with hν
  set Ψ := ContinuousMap.toLp 2 ν ℂ ψ
  set Φ := ContinuousMap.toLp 2 ν ℂ φ
  have hΨ : Ψ =ᵐ[ν] ψ := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) ψ
  have hΦ : Φ =ᵐ[ν] φ := ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) φ
  have hcoef : ∀ g, ⟪Ψ, rightRegularRep Γ μ g Φ⟫_ℂ = ∫ x, conj (ψ x) * φ (rightMul Γ g x) ∂ν := by
    intro g
    rw [L2.inner_def]
    have h2 : (fun x => Φ (rightMul Γ g x)) =ᵐ[ν] fun x => φ (rightMul Γ g x) :=
      (measurePreserving_rightMul μ g).quasiMeasurePreserving.ae_eq_comp hΦ
    refine integral_congr_ae ?_
    filter_upwards [hΨ, coeFn_rightRegularRep Γ μ g Φ, h2] with x h1 h3 h4
    rw [h1, h3, h4, RCLike.inner_apply']
  have hF : Integrable (uncurry fun g x => f g * (conj (ψ x) * φ (rightMul Γ g x))) (μ.prod ν) := by
    have hc : Continuous (uncurry fun g x => f g * (conj (ψ x) * φ (rightMul Γ g x))) := by
      refine (f.continuous.comp continuous_fst).mul
        ((Complex.continuous_conj.comp (ψ.continuous.comp continuous_snd)).mul
          (φ.continuous.comp ?_))
      exact (continuous_rightMul_prod Γ).comp (continuous_snd.prodMk continuous_fst)
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (f.hasCompactSupport.prod isCompact_univ) fun p hp => ?_
    have : p.1 ∉ tsupport f := fun h => hp ⟨h, mem_univ _⟩
    simp [uncurry, image_eq_zero_of_notMem_tsupport this]
  rw [UnitaryRep.inner_integrated]
  calc ∫ g, (UnitaryRep.ccToL1 μ f) g * ⟪Ψ, rightRegularRep Γ μ g Φ⟫_ℂ ∂μ
      = ∫ g, f g * ∫ x, conj (ψ x) * φ (rightMul Γ g x) ∂ν ∂μ :=
        integral_congr_ae ((coeFn_compactSupportToL1 μ f).mono fun g hg => by simp only [hg, hcoef g])
    _ = ∫ g, ∫ x, f g * (conj (ψ x) * φ (rightMul Γ g x)) ∂ν ∂μ := by
        simp_rw [← integral_const_mul]
    _ = ∫ x, ∫ g, f g * (conj (ψ x) * φ (rightMul Γ g x)) ∂μ ∂ν := integral_integral_swap hF
    _ = ∫ x, conj (ψ x) * ∫ g, f g * φ (rightMul Γ g x) ∂μ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← integral_const_mul]
        congr 1
        ext g
        ring
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [integral_mul_rightMul_eq Γ μ f φ x]
end GroundTheory.Automorphic.RightCosetSpace
