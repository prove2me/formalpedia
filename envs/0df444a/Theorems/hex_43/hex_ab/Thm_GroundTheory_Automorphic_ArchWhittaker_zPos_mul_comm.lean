-- Prove2me | Theorems.hex_43.hex_ab.Thm_GroundTheory_Automorphic_ArchWhittaker_zPos_mul_comm
-- name    : GroundTheory.Automorphic.ArchWhittaker.zPos_mul_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:27.56414+00:00
-- url     : https://prove2.me/theorems/43abc52d-2f10-48fc-a244-2fa6b3296326
-- title:
--   Arch Whittaker: z Pos mul comm
-- statement:
--   The Arch Whittaker construction uses the z Pos mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L94-L96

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

theorem GroundTheory.Automorphic.ArchWhittaker.zPos_mul_comm (s : ℝ) (g : FiltrationCocycleLiftCriterion) : zPos s * g = g * zPos s := by sorry
