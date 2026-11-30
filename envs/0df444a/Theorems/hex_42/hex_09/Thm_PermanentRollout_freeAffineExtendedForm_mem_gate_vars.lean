-- Prove2me | Theorems.hex_42.hex_09.Thm_PermanentRollout_freeAffineExtendedForm_mem_gate_vars
-- name    : PermanentRollout.freeAffineExtendedForm_mem_gate_vars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/42096d1c-7534-4101-ac2f-5cbe2756a553
-- title:
--   PermanentRollout.freeAffineExtendedForm_mem_gate_vars
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators Topology Pointwise
open Filter Asymptotics
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.freeAffineExtendedForm_mem_gate_vars
    {k n : ℕ} (form : FreeAffineForm (Fin k))
    (position : ℕ)
    (hposition : ∀ r ∈ form.gateCoefficients.support, r < position)
    (i : Fin n)
    (hi : Sum.inr i ∈
      (freeAffineExtendedForm (n := n) form).vars) :
    i.val < position := by sorry
