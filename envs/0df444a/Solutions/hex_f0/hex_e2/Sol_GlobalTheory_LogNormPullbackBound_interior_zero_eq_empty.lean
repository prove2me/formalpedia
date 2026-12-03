-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.interior_zero_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:33.67569+00:00
-- url     : https://prove2.me/submissions/872bb522-3795-4f67-a2b3-f3c39f4efeed

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_LogNormPullbackBound_sec_zero_iff
import Theorems.hex_1d.hex_66.Thm_GlobalTheory_LogNormPullbackBound_sncMonomial_analytic
import Theorems.hex_d7.hex_86.Thm_GlobalTheory_LogNormPullbackBound_sncMonomial_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution (A : FinHolAtlas d X) (B : FinHolAtlas n Y) (μ : Y → X)
    (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ) (hs : IsSection A L s) {r : ℕ}
    (m₀ : Fin r → ℕ) (W : Fin r → Set Y)
    (hsnc : IsSNC B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) m₀ W) :
    interior {y | s (μ y) (μ y) = 0} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y0 hy0 => ?_
  obtain ⟨ψ, -, hy0ψ, hsrc, σ, -, -, u, -, hu, hfac⟩ := hsnc y0
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (interior {y | s (μ y) (μ y) = 0} ∩ ψ.source)) :=
    ψ.isOpen_inter_preimage_symm (isOpen_interior.inter ψ.open_source)
  have hm : ψ y0 ∈ ψ.target ∩ ψ.symm ⁻¹' (interior {y | s (μ y) (μ y) = 0} ∩ ψ.source) := by
    refine ⟨ψ.map_source hy0ψ, ?_⟩
    simp only [Set.mem_preimage, ψ.left_inv hy0ψ]
    exact ⟨hy0, hy0ψ⟩
  have hev : sncMonomial σ m₀ =ᶠ[nhds (ψ y0)] 0 := by
    filter_upwards [hO.mem_nhds hm] with z hz
    obtain ⟨hzt, hzi, hzs⟩ := hz
    have hw : s (μ (ψ.symm z)) (μ (ψ.symm z)) = 0 := (interior_subset hzi : ψ.symm z ∈ {y | s (μ y) (μ y) = 0})
    have hw2 : s (μ y0) (μ (ψ.symm z)) = 0 :=
      (sec_zero_iff A L s hs (μ y0) (μ (ψ.symm z)) (hsrc hzs)).1 hw
    have hf := hfac _ hzs
    simp only at hf
    rw [hf] at hw2
    have h3 := (mul_eq_zero.1 hw2).resolve_left (hu _ hzs)
    simp only [ψ.right_inv hzt] at h3
    show sncMonomial σ m₀ z = 0
    rw [← h3]
    unfold sncMonomial
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases σ k with _ | i <;> rfl
  have h1 := (sncMonomial_analytic σ m₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ (fun _ => (1 : ℂ)))
  rw [sncMonomial_one] at h1
  simp at h1
end GlobalTheory.LogNormPullbackBound
