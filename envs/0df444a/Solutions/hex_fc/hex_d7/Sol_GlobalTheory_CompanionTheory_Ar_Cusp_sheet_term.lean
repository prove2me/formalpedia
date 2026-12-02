-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.sheet_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:26.64528+00:00
-- url     : https://prove2.me/submissions/c052163d-f9d9-4c5b-8fbf-cd912ff85bc4

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
import Theorems.hex_2b.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_torus_log_re
import Theorems.hex_69.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sheet_local
import Theorems.hex_2c.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_maDensity_const_eq_normSq_jacobian_mul
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_41.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_coord
import Theorems.hex_be.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eq_bsmul_of_segre_eq
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre
import Theorems.hex_f2.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheet_analyticAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)) (n : ℕ) (Ψ : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ) (A : HermLine J) (G : ((Σ k, J k) → ℂ) → ℝ) (t : Fin n → ℂ), IsArithVar P (n + 1) → IsOpen V → DifferentiableOn ℂ γ V → (∀ t ∈ V, γ t ∈ mcPts P) → t ∈ sheetReg Ψ γ V → ContDiffAt ℝ 2 (fun t' => Real.log (A.h (γ t'))) t → (∀ w' ∈ torusSat {γ t}, G w' = G (γ t)) → sheetProj Ψ γ t ∉ badSet P Ψ → sheetDensity P Ψ (fun (_ : Fin n) z => Real.log (A.h z)) G (sheetProj Ψ γ t) (sheetNorm Ψ (γ t)) = G (γ t) * maDensity (fun (_ : Fin n) t' => Real.log (A.h (γ t'))) t / jacN (sheetProj Ψ γ) t := by
  intro K _ J _ P n Ψ V γ A G t hP hV hol hmem ht hC hG hbad
  classical
  obtain ⟨τ, σ, c, hτa, hτt, hdet, hγτ, hσS, hca, hc0, hσc⟩ := sheet_local K J P n Ψ V γ t hP hV hol hmem ht
  have hex : ∃ g, IsSheet P Ψ (sheetProj Ψ γ t) (sheetNorm Ψ (γ t)) g := ⟨σ, hσS⟩
  unfold sheetDensity
  rw [dif_pos hex]
  obtain ⟨g, hgdef⟩ : ∃ g, g = hex.choose := ⟨_, rfl⟩
  have hg : IsSheet P Ψ (sheetProj Ψ γ t) (sheetNorm Ψ (γ t)) g := hgdef ▸ hex.choose_spec
  rw [← hgdef]
  have hseg : (fun y' => segre (σ y')) =ᶠ[𝓝 (sheetProj Ψ γ t)] fun y' => segre (g y') := by
    by_contra hne
    exact hbad ⟨_, σ, g, hσS, hg, hne⟩
  have hga : AnalyticAt ℂ g (sheetProj Ψ γ t) := sheet_analyticAt osgood hg
  have hσa : AnalyticAt ℂ σ (sheetProj Ψ γ t) := sheet_analyticAt osgood hσS
  have hσ0 := hσS.2.self_of_nhds.2.1.1
  choose i0 hi0 using hσ0
  have hcont : ∀ᶠ y' in 𝓝 (sheetProj Ψ γ t), ∀ k, σ y' ⟨k, i0 k⟩ ≠ 0 :=
    eventually_all.mpr fun k => (analyticAt_coord hσa ⟨k, i0 k⟩).continuousAt.eventually_ne (hi0 k)
  have hrel : ∀ᶠ y' in 𝓝 (sheetProj Ψ γ t), g y' = GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul
      (fun k => g y' ⟨k, i0 k⟩ / σ y' ⟨k, i0 k⟩) (σ y') := by
    filter_upwards [hcont, hseg] with y' h1 h2
    exact (eq_bsmul_of_segre_eq i0 h1 h2).2
  have hg0 : ∀ k, g (sheetProj Ψ γ t) ⟨k, i0 k⟩ ≠ 0 :=
    (eq_bsmul_of_segre_eq i0 hcont.self_of_nhds hseg.self_of_nhds).1
  obtain ⟨G₁, hG₁a, hG₁⟩ := torus_log_re K J n A σ g (fun k y' => g y' ⟨k, i0 k⟩ / σ y' ⟨k, i0 k⟩) _ hσa
    (fun k => ⟨i0 k, hi0 k⟩) (fun k => (analyticAt_coord hga _).div (analyticAt_coord hσa _) (hi0 k))
    (fun k => div_ne_zero (hg0 k) (hi0 k)) hrel
  have hz : ∀ k, ∃ i, γ (τ (sheetProj Ψ γ t)) ⟨k, i⟩ ≠ 0 := by
    rw [hτt]
    exact (hmem t ht.1).1
  obtain ⟨G₂, hG₂a, hG₂⟩ := torus_log_re K J n A (fun y => γ (τ y)) σ c _ hγτ hz hca hc0 hσc
  have hCτ : ContDiffAt ℝ 2 (fun t' => Real.log (A.h (γ t'))) (τ (sheetProj Ψ γ t)) := by
    rw [hτt]
    exact hC
  have hMA := maDensity_const_eq_normSq_jacobian_mul n (fun t' => Real.log (A.h (γ t')))
    (fun y' => Real.log (A.h (g y'))) τ (fun y' => G₁ y' + G₂ y') (sheetProj Ψ γ t) hτa (hG₁a.add hG₂a) hCτ
    (by
      filter_upwards [hG₁, hG₂] with y' h1 h2
      rw [h1, h2, Complex.add_re]
      ring)
  rw [hMA, hτt]
  have hgt : g (sheetProj Ψ γ t) ∈ torusSat {γ t} := by
    have h1 : segre (g (sheetProj Ψ γ t)) = (Ψ (segre (γ t)) 0)⁻¹ • segre (γ t) := hg.1
    obtain ⟨a, ha, haz⟩ := sameOrbit_of_segre (hmem t ht.1).1 _ (inv_ne_zero ht.2.1) h1
    exact ⟨γ t, rfl, a, ha, haz⟩
  rw [hG _ hgt]
  have hJ : jacN (sheetProj Ψ γ) t ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  field_simp
  linear_combination (G (γ t) * maDensity (fun (_ : Fin n) t' => Real.log (A.h (γ t'))) t) * hdet
end GlobalTheory.CompanionTheory.Ar.Cusp
