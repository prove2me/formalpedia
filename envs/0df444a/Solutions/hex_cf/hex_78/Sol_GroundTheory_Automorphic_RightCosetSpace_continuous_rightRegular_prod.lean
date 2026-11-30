-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.continuous_rightRegular_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:37:21.953283+00:00
-- url     : https://prove2.me/submissions/d8e62e17-0e3f-4bee-a73e-60aaa8ff38dd

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Theorems.hex_16.hex_b4.Thm_GroundTheory_Automorphic_RightCosetSpace_continuous_rightRegular_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant]
variable [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution :
    Continuous fun p : G × Lp ℂ 2 (quotientMeasure Γ μ) ↦ rightRegular Γ μ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, φ₀⟩ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h1 := (continuous_rightRegular_apply Γ μ φ₀).tendsto g₀
  have h2 : ∀ᶠ p : G × Lp ℂ 2 (quotientMeasure Γ μ) in 𝓝 (g₀, φ₀),
      dist (rightRegular Γ μ p.1 φ₀) (rightRegular Γ μ g₀ φ₀) < ε / 2 :=
    (Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)).prod_inl_nhds φ₀
  have h3 : ∀ᶠ p : G × Lp ℂ 2 (quotientMeasure Γ μ) in 𝓝 (g₀, φ₀), dist p.2 φ₀ < ε / 2 :=
    (Metric.tendsto_nhds.1 tendsto_id (ε / 2) (by positivity)).prod_inr_nhds g₀
  filter_upwards [h2, h3] with p hp2 hp3
  calc dist (rightRegular Γ μ p.1 p.2) (rightRegular Γ μ g₀ φ₀)
      ≤ dist (rightRegular Γ μ p.1 p.2) (rightRegular Γ μ p.1 φ₀) +
          dist (rightRegular Γ μ p.1 φ₀) (rightRegular Γ μ g₀ φ₀) := dist_triangle _ _ _
    _ = dist p.2 φ₀ + dist (rightRegular Γ μ p.1 φ₀) (rightRegular Γ μ g₀ φ₀) := by
        rw [LinearIsometryEquiv.dist_map]
    _ < ε := by linarith
end GroundTheory.Automorphic.RightCosetSpace
