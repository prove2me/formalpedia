-- Prove2me | Theorems.hex_3e.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_dominant_zero_of_gaussNorm_sub_one_lt
-- name    : GroundTheory.PAdicHodge.Laurent.dominant_zero_of_gaussNorm_sub_one_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:07.076158+00:00
-- url     : https://prove2.me/theorems/3e6820f0-dd8b-56b5-8802-a6913a9a9ed1
-- title:
--   Laurent: dominant zero of gauss Norm sub one lt
-- statement:
--   The Laurent construction uses the dominant zero of gauss Norm sub one lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaPreparation.lean#L24-L54

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.dominant_zero_of_gaussNorm_sub_one_lt (hρ : 0 < ρ) {u : ℤ → K} (hu : ConvergesAt u ρ)
    (h1 : gaussNorm (u - Pi.single 0 1) ρ < 1) :
    u ≠ 0 ∧ lowIndex u ρ = 0 ∧ highIndex u ρ = 0 := by sorry
