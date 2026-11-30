-- Prove2me | Theorems.hex_43.hex_f3.Thm_GlobalTheory_padicAlgCl_norm_ratCast
-- name    : GlobalTheory.padicAlgCl_norm_ratCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:02.287774+00:00
-- url     : https://prove2.me/theorems/43f38d6f-d206-5c08-9991-4624503209be
-- title:
--   Global Theory: padic Alg Cl norm rat Cast
-- statement:
--   The Global Theory construction uses the padic Alg Cl norm rat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilOrbitalMeasure.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilOrbitalMeasure.lean#L6-L8

import Mathlib
import Definitions.hex_0c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilOrbitalMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.padicAlgCl_norm_ratCast (q : ℕ) [Fact q.Prime] (c : ℚ) :
    ‖(c : PadicAlgCl q)‖ = ‖((c : ℚ) : ℚ_[q])‖ := by sorry
