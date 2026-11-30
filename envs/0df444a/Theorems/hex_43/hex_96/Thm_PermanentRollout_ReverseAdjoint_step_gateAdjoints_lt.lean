-- Prove2me | Theorems.hex_43.hex_96.Thm_PermanentRollout_ReverseAdjoint_step_gateAdjoints_lt
-- name    : PermanentRollout.ReverseAdjoint.step_gateAdjoints_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/439622f2-5c98-4f14-a994-106083e46f36
-- title:
--   PermanentRollout.ReverseAdjoint.step_gateAdjoints_lt
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
noncomputable section
open scoped BigOperators
open PermanentRollout.ReverseAdjoint

theorem PermanentRollout.ReverseAdjoint.step_gateAdjoints_lt {ι : Type*}
    (values : Array (MvPolynomial ι ℂ))
    (state : ReverseAdjoint ι)
    (instruction : FreeAffineInstruction ι) (position : ℕ)
    (hvalid : instruction.referencesBounded position)
    (hstate : ∀ index, state.gateAdjoints index ≠ 0 →
      index < position + 1) :
    ∀ index,
      (step values state (instruction, position)).gateAdjoints index ≠ 0 →
        index < position := by sorry
