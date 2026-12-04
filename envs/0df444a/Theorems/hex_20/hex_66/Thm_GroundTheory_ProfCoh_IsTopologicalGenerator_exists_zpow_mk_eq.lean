-- Prove2me | Theorems.hex_20.hex_66.Thm_GroundTheory_ProfCoh_IsTopologicalGenerator_exists_zpow_mk_eq
-- name    : GroundTheory.ProfCoh.IsTopologicalGenerator.exists_zpow_mk_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:54.497018+00:00
-- url     : https://prove2.me/theorems/2066766d-f063-5eed-8a39-21e05cf4dbbd
-- title:
--   Is Topological Generator: exists zpow mk eq
-- statement:
--   The Is Topological Generator construction uses the exists zpow mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L24-L33

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.IsTopologicalGenerator.exists_zpow_mk_eq {σ : G} (hσ : IsTopologicalGenerator σ) (U : Subgroup G)
    [U.Normal] (hU : IsOpen (U : Set G)) (y : G ⧸ U) : ∃ m : ℤ, (QuotientGroup.mk σ : G ⧸ U) ^ m = y := by sorry
