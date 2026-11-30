-- Prove2me | Theorems.hex_0f.hex_92.Thm_GlobalTheory_SymSqForm_Good_diag_eq
-- name    : GlobalTheory.SymSqForm.Good.diag_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:50.489353+00:00
-- url     : https://prove2.me/theorems/0f926f97-3d98-45eb-b88a-baee32854cf1
-- title:
--   Good: diag eq
-- statement:
--   The Good construction uses the diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L119-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L119-L135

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
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}

theorem GlobalTheory.SymSqForm.Good.diag_eq (hf : Good f) (a b : Fin n) :
    f (Q (e a) (e a)) (Q (e a) (e a)) = f (Q (e b) (e b)) (Q (e b) (e b)) := by sorry
