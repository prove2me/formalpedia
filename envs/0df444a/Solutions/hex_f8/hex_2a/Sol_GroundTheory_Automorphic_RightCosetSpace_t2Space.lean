-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.t2Space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:58:11.4601+00:00
-- url     : https://prove2.me/submissions/f985b79b-a08d-43c5-b2fa-44a1042e5e32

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
variable [DiscreteTopology Γ]
variable [T2Space G]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution [LocallyCompactSpace G] : T2Space (RightCosetSpace Γ) := inferInstance
end GroundTheory.Automorphic.RightCosetSpace
