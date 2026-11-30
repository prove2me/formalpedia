-- Prove2me | Theorems.hex_42.hex_12.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_kak
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_kak
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:24.317792+00:00
-- url     : https://prove2.me/theorems/42125427-38be-56c5-9991-7c576c84818d
-- title:
--   Arch Whittaker: exists kak
-- statement:
--   The Arch Whittaker construction uses the exists kak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L409-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L409-L456

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.ArchWhittaker.exists_kak (g : FiltrationCocycleLiftCriterion) : ∃ (α β : ℝ) (D : FiltrationCocycleLiftCriterion), iotaG D = D ∧ g = kMat α * D * kMat β := by sorry
