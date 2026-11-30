-- Prove2me | Theorems.hex_3c.hex_74.Thm_GroundTheory_Automorphic_ArchWhittaker_Ad_kMat_lS
-- name    : GroundTheory.Automorphic.ArchWhittaker.Ad_kMat_lS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:29:04.747958+00:00
-- url     : https://prove2.me/theorems/3c747631-67f0-4d5c-af6a-581c4f070457
-- title:
--   Arch Whittaker: Ad k Mat l S
-- statement:
--   The Arch Whittaker construction uses the Ad k Mat l S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L233-L240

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

theorem GroundTheory.Automorphic.ArchWhittaker.Ad_kMat_lS (θ : ℝ) :
    hGL2.Ad (kMat θ) lS = Real.sin (2 * θ) • lH + Real.cos (2 * θ) • lS := by sorry
