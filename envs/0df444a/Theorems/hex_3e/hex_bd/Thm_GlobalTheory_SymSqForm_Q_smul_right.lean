-- Prove2me | Theorems.hex_3e.hex_bd.Thm_GlobalTheory_SymSqForm_Q_smul_right
-- name    : GlobalTheory.SymSqForm.Q_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:28:03.918269+00:00
-- url     : https://prove2.me/theorems/3ebd3dd9-bdac-4672-aed1-398ca084afbf
-- title:
--   Sym Sq Form: Q smul right
-- statement:
--   The Sym Sq Form construction uses the Q smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L28-L29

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

theorem GlobalTheory.SymSqForm.Q_smul_right (a : ℂ) (x y : Fin n → ℂ) : Q x (a • y) = a • Q x y := by sorry
