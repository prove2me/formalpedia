-- Prove2me | Theorems.hex_14.hex_99.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_inv
-- name    : GroundTheory.Automorphic.ArchWhittaker.kMat_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:46.288243+00:00
-- url     : https://prove2.me/theorems/1499f802-b3a4-50d8-80b4-a52860e88699
-- title:
--   Arch Whittaker: k Mat inv
-- statement:
--   The Arch Whittaker construction uses the k Mat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L205-L206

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

theorem GroundTheory.Automorphic.ArchWhittaker.kMat_inv (θ : ℝ) : (kMat θ)⁻¹ = kMat (-θ) := by sorry
