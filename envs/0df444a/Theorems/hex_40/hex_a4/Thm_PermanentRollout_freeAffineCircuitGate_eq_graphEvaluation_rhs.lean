-- Prove2me | Theorems.hex_40.hex_a4.Thm_PermanentRollout_freeAffineCircuitGate_eq_graphEvaluation_rhs
-- name    : PermanentRollout.freeAffineCircuitGate_eq_graphEvaluation_rhs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:38.420988+00:00
-- url     : https://prove2.me/theorems/40a41305-c869-4af2-bdf3-a93a5c628e89
-- title:
--   PermanentRollout.freeAffineCircuitGate_eq_graphEvaluation_rhs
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

theorem PermanentRollout.freeAffineCircuitGate_eq_graphEvaluation_rhs
    {k : ℕ} (circuit : FreeAffineCircuit (Fin k))
    (j : Fin circuit.program.length) :
    freeAffineCircuitGate circuit j =
      freeAffineCircuitGraphEvaluation circuit
        (freeAffineInstructionRhs
          (n := circuit.program.length) (circuit.program.get j)) := by sorry
