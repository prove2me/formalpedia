-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_eq_map_fundamentalDomainEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:48.93506+00:00
-- url     : https://prove2.me/submissions/09802289-082c-4313-9113-9b41ebec4c3e

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure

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
theorem _root_.solution :
    quotientMeasure Γ μ = Measure.map (fundamentalDomainEquiv Γ) (μ.comap Subtype.val) := by
  rw [quotientMeasure, ← map_comap_subtype_coe (measurableSet_fundamentalDomain Γ),
    Measure.map_map (measurable_mk Γ) measurable_subtype_coe]
  rfl
end GroundTheory.Automorphic.RightCosetSpace
