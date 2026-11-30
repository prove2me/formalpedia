-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Push.sheet_cxHessian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:54:02.728005+00:00
-- url     : https://prove2.me/submissions/a5306c77-c8a2-4ab3-900b-f98661d3d092

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
import Theorems.hex_36.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_cxHessian_eq_of_torus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem _root_.solution (M : CxModel P e) {σ : (Fin e → ℂ) → (Fin e → ℂ)}
    {γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y u : Fin e → ℂ} {x : M.Xc} {j : Fin M.atlas.n}
    (hσ : AnalyticAt ℂ σ y) (hσy : σ y = u) (hu : u ∈ (M.atlas.chart j).target)
    (hsu : (M.atlas.chart j).symm u = x) (hγ' : AnalyticAt ℂ γ' y)
    (hpts : ∀ᶠ y' in 𝓝 y, γ' y' ∈ mcPts P ∧ M.proj (γ' y') = (M.atlas.chart j).symm (σ y'))
    (L : HermLine ι) (r : ℝ) (ϕ : M.Xc → ℝ)
    (hϕ : ContDiffAt ℝ 2 (ϕ ∘ (M.atlas.chart j).symm) u)
    {U : Set M.Xc} (hU : IsOpen U) (hxU : x ∈ U) {s : M.Xc → (Σ k, ι k) → ℂ}
    (hs : ∀ y' ∈ U, s y' ∈ mcPts P ∧ M.proj (s y') = y')
    (hsa : ∀ p, M.atlas.HoloOn U fun y' => s y' p) {G : M.Xc → ℂ} (hG : M.atlas.HoloOn U G)
    (hpot : ∀ y' ∈ U, ϕ y' - r * Real.log (L.h (s y')) = (G y').re) :
    cxHessian (fun y' => r * Real.log (L.h (γ' y'))) y =
      cxHessian ((ϕ ∘ (M.atlas.chart j).symm) ∘ σ) y := by
  have hmem : u ∈ (M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' U :=
    ⟨hu, by rw [Set.mem_preimage, hsu]; exact hxU⟩
  have hopen := (M.atlas.chart j).isOpen_inter_preimage_symm hU
  have hev : ∀ᶠ y' in 𝓝 y, σ y' ∈ (M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' U :=
    hσ.continuousAt.preimage_mem_nhds (by rw [hσy]; exact hopen.mem_nhds hmem)
  have hγ₁ : AnalyticAt ℂ (fun y' => s ((M.atlas.chart j).symm (σ y'))) y :=
    analyticAt_pi_iff.mpr fun p => (hsa p j u hmem).comp_of_eq hσ hσy
  have hG₁ : AnalyticAt ℂ (fun y' => G ((M.atlas.chart j).symm (σ y'))) y :=
    (hG j u hmem).comp_of_eq hσ hσy
  have hψ : ContDiffAt ℝ 2 ((ϕ ∘ (M.atlas.chart j).symm) ∘ σ) y :=
    ContDiffAt.comp y (by rw [hσy]; exact hϕ) (hσ.contDiffAt.restrict_scalars ℝ)
  refine cxHessian_eq_of_torus L r hγ₁ hγ' ?_ ?_ hψ hG₁ ?_
  · show ∀ k, ∃ i, s ((M.atlas.chart j).symm (σ y)) ⟨k, i⟩ ≠ 0
    rw [hσy, hsu]
    exact (hs x hxU).1.1
  · filter_upwards [hev, hpts] with y' h1 ⟨h2, h3⟩
    have h4 := hs _ h1.2
    obtain ⟨c, hc, h⟩ := (M.fibre _ h4.1 _ h2).mp (h4.2.trans h3.symm)
    exact ⟨c, hc, h⟩
  · filter_upwards [hev] with y' h1
    exact hpot _ h1.2
end GlobalTheory.CompanionTheory.Ar.Giv.Push
