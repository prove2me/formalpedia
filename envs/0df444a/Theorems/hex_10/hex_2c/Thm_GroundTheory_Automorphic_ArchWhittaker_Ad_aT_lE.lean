-- Prove2me | Theorems.hex_10.hex_2c.Thm_GroundTheory_Automorphic_ArchWhittaker_Ad_aT_lE
-- name    : GroundTheory.Automorphic.ArchWhittaker.Ad_aT_lE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:50:52.013839+00:00
-- url     : https://prove2.me/theorems/102cbca5-4c8b-4e0b-befe-911f0c7ca0b5
-- title:
--   Arch Whittaker: Ad a T l E
-- statement:
--   The Arch Whittaker construction uses the Ad a T l E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L217-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L217-L222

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

theorem GroundTheory.Automorphic.ArchWhittaker.Ad_aT_lE (t : ℝ) : hGL2.Ad (aT t) lE = Real.exp (2 * t) • lE := by sorry
