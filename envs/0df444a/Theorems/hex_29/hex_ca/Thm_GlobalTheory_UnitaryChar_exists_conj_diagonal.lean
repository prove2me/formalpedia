-- Prove2me | Theorems.hex_29.hex_ca.Thm_GlobalTheory_UnitaryChar_exists_conj_diagonal
-- name    : GlobalTheory.UnitaryChar.exists_conj_diagonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T21:39:06.968006+00:00
-- url     : https://prove2.me/theorems/29caeac4-2f56-4bfd-8a7c-2793aa02498d
-- title:
--   Unitary Char: exists conj diagonal
-- statement:
--   The Unitary Char construction uses the exists conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryGroupContinuousCharEqDetZpow.lean#L9-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryGroupContinuousCharEqDetZpow.lean#L9-L85

import Mathlib
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CircleHomEqZpow
import Definitions.hex_91.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupContinuousCharEqDetZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnitaryChar
variable {n : ℕ}

theorem GlobalTheory.UnitaryChar.exists_conj_diagonal (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (V : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
      ((V⁻¹ * u * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = diagonal d := by sorry
