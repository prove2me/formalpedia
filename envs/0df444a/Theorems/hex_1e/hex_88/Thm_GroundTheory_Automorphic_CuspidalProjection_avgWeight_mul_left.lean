-- Prove2me | Theorems.hex_1e.hex_88.Thm_GroundTheory_Automorphic_CuspidalProjection_avgWeight_mul_left
-- name    : GroundTheory.Automorphic.CuspidalProjection.avgWeight_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:34.822153+00:00
-- url     : https://prove2.me/theorems/1e88b3b1-2b6f-498d-a5ad-4474b5491d32
-- title:
--   Cuspidal Projection: avg Weight mul left
-- statement:
--   The Cuspidal Projection construction uses the avg Weight mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L58-L64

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
variable {ν : Measure B}

theorem GroundTheory.Automorphic.CuspidalProjection.avgWeight_mul_left [ν.IsAddLeftInvariant] (hu : IsProperHom u) (β : G → ℝ) (b' : B)
    (z : G) : avgWeight ν u β (u b' * z) = avgWeight ν u β z := by sorry
