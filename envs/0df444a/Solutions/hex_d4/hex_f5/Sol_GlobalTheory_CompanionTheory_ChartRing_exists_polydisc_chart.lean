-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartRing.exists_polydisc_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:02:54.198049+00:00
-- url     : https://prove2.me/submissions/0ffbbaae-95fb-4ee3-b527-919f54edf6b3

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_3d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicFamilyOfHoms
import Theorems.hex_4b.hex_42.Thm_GlobalTheory_CompanionTheory_ChartRing_anChart_span
import Theorems.hex_d6.hex_1a.Thm_GlobalTheory_CompanionTheory_ChartRing_exists_dvd_polynomial
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_CompanionTheory_ChartRing_eq_zero_of_eval_polydisc
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_CompanionTheory_ChartRing_apply_aeval
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartRing
open MvPolynomial
namespace GlobalTheory.CompanionTheory.ChartRing
theorem _root_.solution : ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (D : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension D k A] (σ : k →+* ℂ) (ψ₀ : A →+* ℂ), ψ₀.comp (algebraMap k A) = σ → ∃ Ψ : (Fin D → ℂ) → (A →+* ℂ), IsHolPts (ball 0 1) Ψ ∧ Ψ 0 = ψ₀ ∧ (∀ z ∈ ball (0 : Fin D → ℂ) 1, (Ψ z).comp (algebraMap k A) = σ) ∧ ∀ a : A, (∀ z ∈ ball (0 : Fin D → ℂ) 1, Ψ z a = 0) → a = 0 := by
  intro k A _ _ _ _ D hsm σ ψ₀ h₀
  haveI : Algebra.FiniteType k A := by
    obtain ⟨I, J, _, _, P, -⟩ := hsm.out
    exact P.finiteType
  obtain ⟨N, g, f, B, ε, Ψ₁, ε0, hB, hch, hhol, hlast, hspan⟩ := anChart_span D σ ψ₀ h₀
  obtain ⟨hb₀, hΨ₀⟩ := hlast ψ₀ h₀ fun j => by simpa using ε0
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hB _ hb₀
  set b₀ : Fin D → ℂ := fun i => ψ₀ (f i) with hb₀def
  have hρ : 0 < r / 2 := by positivity
  set ρ : ℝ := r / 2 with hρdef
  let c : (Fin D → ℂ) → Fin D → ℂ := fun z => b₀ + (ρ : ℂ) • z
  have hc : ∀ z ∈ ball (0 : Fin D → ℂ) 1, c z ∈ B := fun z hz => hr (by
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have : c z - b₀ = (ρ : ℂ) • z := by simp [c]
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg z])
  have hv : ∀ q : MvPolynomial (Fin D) k, (∀ z ∈ ball (0 : Fin D → ℂ) 1, Ψ₁ (c z) (aeval f q) = 0) → q = 0 := fun q hq => by
    have : map σ q = 0 := eq_zero_of_eval_polydisc _ b₀ hρ fun z hz => by
      have h₁ := apply_aeval f σ (Ψ₁ (c z)) (hch _ (hc z hz)).1 q
      have h₂ : (fun i => Ψ₁ (c z) (f i)) = c z := funext (hch _ (hc z hz)).2
      rw [hq z hz, h₂] at h₁
      exact h₁.symm
    exact map_injective σ σ.injective (by simpa using this)
  refine ⟨fun z => Ψ₁ (c z), ⟨Metric.isOpen_ball, fun a => ?_⟩, ?_, fun z hz => (hch _ (hc z hz)).1, fun a ha => ?_⟩
  · have hd : DifferentiableOn ℂ c (ball 0 1) := by
      simp only [c]; fun_prop
    exact (hhol a).comp hd hc
  · simp only [c, smul_zero, add_zero]; exact hΨ₀
  · by_contra ha0
    have hinj : Function.Injective (aeval f : MvPolynomial (Fin D) k →ₐ[k] A) :=
      (injective_iff_map_eq_zero _).2 fun q hq => hv q fun z _ => by simp [hq]
    obtain ⟨q, hq0, w, hw⟩ := exists_dvd_polynomial f hspan hinj ha0
    exact hq0 (hv q fun z hz => by rw [hw, map_mul, ha z hz, zero_mul])
end GlobalTheory.CompanionTheory.ChartRing
