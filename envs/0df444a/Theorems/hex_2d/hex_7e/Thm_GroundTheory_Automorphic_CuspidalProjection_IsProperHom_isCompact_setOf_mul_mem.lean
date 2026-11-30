-- Prove2me | Theorems.hex_2d.hex_7e.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_isCompact_setOf_mul_mem
-- name    : GroundTheory.Automorphic.CuspidalProjection.IsProperHom.isCompact_setOf_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:10.952853+00:00
-- url     : https://prove2.me/theorems/2d7eb883-7fc9-40e2-89d8-b350e41b974b
-- title:
--   Is Proper Hom: is Compact set Of mul mem
-- statement:
--   The Is Proper Hom construction uses the is Compact set Of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L38-L42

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

theorem GroundTheory.Automorphic.CuspidalProjection.IsProperHom.isCompact_setOf_mul_mem {C : Set G} (hC : IsCompact C) (z : G) :
    IsCompact {b | u b * z ∈ C} := by sorry
