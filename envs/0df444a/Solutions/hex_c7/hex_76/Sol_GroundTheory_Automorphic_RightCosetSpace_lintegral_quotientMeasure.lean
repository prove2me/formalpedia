-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.lintegral_quotientMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:33.95072+00:00
-- url     : https://prove2.me/submissions/1d80b0e4-1fca-4bdb-93f0-30fb3ab7881a

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_dc.hex_2b.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_eq_map_fundamentalDomainEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (h : RightCosetSpace Γ → ℝ≥0∞) :
    ∫⁻ x, h x ∂quotientMeasure Γ μ = ∫⁻ g in fundamentalDomain Γ, h (mk Γ g) ∂μ := by
  rw [quotientMeasure_eq_map_fundamentalDomainEquiv, lintegral_map_equiv,
    ← lintegral_subtype_comap (measurableSet_fundamentalDomain Γ)]
  rfl
end GroundTheory.Automorphic.RightCosetSpace
