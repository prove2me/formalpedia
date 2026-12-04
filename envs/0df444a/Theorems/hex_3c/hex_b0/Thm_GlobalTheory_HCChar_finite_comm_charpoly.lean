-- Prove2me | Theorems.hex_3c.hex_b0.Thm_GlobalTheory_HCChar_finite_comm_charpoly
-- name    : GlobalTheory.HCChar.finite_comm_charpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:14.18515+00:00
-- url     : https://prove2.me/theorems/3cb01b3e-cc82-52a7-afd8-c0f6110d81f7
-- title:
--   HCChar: finite comm charpoly
-- statement:
--   The HCChar construction uses the finite comm charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L29-L58

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_ca.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylGroupOrderNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial GlobalTheory.Orb GlobalTheory.HCChar
open Formalism.REAL (UJ)
open GlobalTheory GlobalTheory.HCChar

theorem GlobalTheory.HCChar.finite_comm_charpoly {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsRegSS S) :
    {M : Matrix (Fin n) (Fin n) ℂ | M * S = S * M ∧ M.charpoly = S.charpoly}.Finite := by sorry
