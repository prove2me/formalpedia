-- Prove2me | Theorems.hex_3e.hex_3e.Thm_GlobalTheory_T_harishChandraSeriesCentralIdempotent_ne_zero
-- name    : GlobalTheory.T.harishChandraSeriesCentralIdempotent_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:25.236723+00:00
-- url     : https://prove2.me/theorems/3e3e6401-440e-5c6f-8f0b-74fc91614b47
-- title:
--   T: harish Chandra Series Central Idempotent ne zero
-- statement:
--   The T construction uses the harish Chandra Series Central Idempotent ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraSeriesCentralIdempotentNeZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraSeriesCentralIdempotentNeZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraSeriesCentralIdempotentNeZero
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraSeriesCentralIdempotentNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harishChandraSeriesCentralIdempotent_ne_zero : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), Green → ∀ (n : ℕ) (f : (ZMod g)[X]), f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 → eSerC L n f ≠ 0 := by sorry
