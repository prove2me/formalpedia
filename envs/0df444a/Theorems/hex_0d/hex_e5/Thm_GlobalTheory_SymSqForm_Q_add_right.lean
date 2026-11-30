-- Prove2me | Theorems.hex_0d.hex_e5.Thm_GlobalTheory_SymSqForm_Q_add_right
-- name    : GlobalTheory.SymSqForm.Q_add_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:29.680568+00:00
-- url     : https://prove2.me/theorems/0de5718d-72e7-5c60-8cab-3acbd9bf8a76
-- title:
--   Sym Sq Form: Q add right
-- statement:
--   The Sym Sq Form construction uses the Q add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L25-L26

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}

theorem GlobalTheory.SymSqForm.Q_add_right (x y y' : Fin n → ℂ) : Q x (y + y') = Q x y + Q x y' := by sorry
