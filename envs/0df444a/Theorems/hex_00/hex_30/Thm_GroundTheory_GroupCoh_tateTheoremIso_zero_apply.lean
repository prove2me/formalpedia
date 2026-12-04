-- Prove2me | Theorems.hex_00.hex_30.Thm_GroundTheory_GroupCoh_tateTheoremIso_zero_apply
-- name    : GroundTheory.GroupCoh.tateTheoremIso_zero_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:49.903378+00:00
-- url     : https://prove2.me/theorems/00304548-0135-56f6-845c-f6011ef2f18a
-- title:
--   Group Coh: tate Theorem Iso zero apply
-- statement:
--   The Group Coh construction uses the tate Theorem Iso zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateTheorem.lean#L55-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateTheorem.lean#L55-L95

import Mathlib
import Definitions.hex_d2.hex_36.Def_GroundTheory_TateCohomology_SplittingCohTrivial
import Definitions.hex_00.hex_20.Def_GroundTheory_TateCohomology_TateDeltaZero
import Definitions.hex_cc.hex_a6.Def_GroundTheory_TateCohomology_TateSubgroupMaps
import Definitions.hex_e5.hex_9d.Def_GroundTheory_TateCohomology_TateTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory Limits Rep
open GroundTheory GroundTheory.GroupCoh
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup G,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup G) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
include h1 h2 h3
variable (S : Subgroup G) [Fintype S]

theorem GroundTheory.GroupCoh.tateTheoremIso_zero_apply :
    (tateIsoH (res S.subtype M) (0 + 2) 2 (by norm_num)).hom.hom
      ((tateTheoremIso M u h1 h2 h3 S 0).hom.hom (tateOneClass S)) =
      groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u := by sorry
