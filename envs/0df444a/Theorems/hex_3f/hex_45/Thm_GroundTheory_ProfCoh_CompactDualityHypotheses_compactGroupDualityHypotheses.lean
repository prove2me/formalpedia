-- Prove2me | Theorems.hex_3f.hex_45.Thm_GroundTheory_ProfCoh_CompactDualityHypotheses_compactGroupDualityHypotheses
-- name    : GroundTheory.ProfCoh.CompactDualityHypotheses.compactGroupDualityHypotheses
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:41.31859+00:00
-- url     : https://prove2.me/theorems/3f453077-6f04-5043-ae9b-f03e564a19e0
-- title:
--   Compact Duality Hypotheses: compact Group Duality Hypotheses
-- statement:
--   The Compact Duality Hypotheses construction uses the compact Group Duality Hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L222-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L222-L225

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactDualityHypotheses
variable (H : CompactDualityHypotheses φ n D t U₀)
include H

theorem GroundTheory.ProfCoh.CompactDualityHypotheses.compactGroupDualityHypotheses : CompactGroupDualityHypotheses φ n D t U₀ := by sorry
