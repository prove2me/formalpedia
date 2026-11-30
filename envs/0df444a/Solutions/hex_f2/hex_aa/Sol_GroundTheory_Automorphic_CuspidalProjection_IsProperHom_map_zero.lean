-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:14.89895+00:00
-- url     : https://prove2.me/submissions/cb2bf8e6-2dbe-4a73-80f7-7e73abfa8715

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
open GroundTheory.Automorphic.CuspidalProjection.IsProperHom
variable (hu : IsProperHom u)
include hu
namespace GroundTheory.Automorphic.CuspidalProjection.IsProperHom
theorem _root_.solution : u 0 = 1 := by
  have h := hu.map_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)
end GroundTheory.Automorphic.CuspidalProjection.IsProperHom
