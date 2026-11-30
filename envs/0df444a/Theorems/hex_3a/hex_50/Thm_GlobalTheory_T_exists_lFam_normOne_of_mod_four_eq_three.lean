-- Prove2me | Theorems.hex_3a.hex_50.Thm_GlobalTheory_T_exists_lFam_normOne_of_mod_four_eq_three
-- name    : GlobalTheory.T.exists_lFam_normOne_of_mod_four_eq_three
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:09.252214+00:00
-- url     : https://prove2.me/theorems/3a50532a-6002-59f4-97a6-73644591bf1f
-- title:
--   T: exists l Fam norm One of mod four eq three
-- statement:
--   The T construction uses the exists l Fam norm One of mod four eq three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRayStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLFamRayStatement.lean#L8-L9

import Mathlib
import Definitions.hex_be.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRay
import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_19.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLFamRayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lFam_normOne_of_mod_four_eq_three : ∀ d M : ℕ, d.Prime → d % 4 = 3 → 100 ≤ d → 3 ≤ M → ∃ 𝓕 : LFam, 𝓕.B = (4 * (d : ℝ) * (M : ℝ) ^ 2) ∧ ∀ p : ℕ, p.Prime → 𝓕.lam 0 p ≠ 0 → GlobalTheory.Mem.An.NormOne d M p := by sorry
