-- Prove2me | Theorems.hex_1f.hex_2c.Thm_GlobalTheory_log_levelGroup_le_and_level_large
-- name    : GlobalTheory.log_levelGroup_le_and_level_large
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:52:14.400186+00:00
-- url     : https://prove2.me/theorems/1f2c7ec2-cd31-5e49-af5a-cd0f94b2e1f3
-- title:
--   Global Theory: log level Group le and level large
-- statement:
--   The Global Theory construction uses the log level Group le and level large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogLevelGroupLeAndLevelLarge.lean#L19-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogLevelGroupLeAndLevelLarge.lean#L19-L96

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_0a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RpowLeExpRpowEventually
import Definitions.hex_ba.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogLevelGroupLeAndLevelLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.log_levelGroup_le_and_level_large : ∀ (eps : ℝ) (Fm : FamP eps), (∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, lam0 (Fm.D x i) ≤ x ^ (15 : ℝ) ∧ 8 * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.r : ℝ) / ((min ((Fm.D x i).host.g 0) ((Fm.D x i).host.g 1) : ℕ) : ℝ) ≤ 1 / 3 ∧ 1 ≤ (Fm.L x i).sc.b) := by sorry
