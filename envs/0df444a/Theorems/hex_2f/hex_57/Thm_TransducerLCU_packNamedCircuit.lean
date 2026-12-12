-- Prove2me | Theorems.hex_2f.hex_57.Thm_TransducerLCU_packNamedCircuit
-- name    : TransducerLCU.packNamedCircuit
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:01:14.688011+00:00
-- url     : https://prove2.me/theorems/2f572e80-7a3b-5706-b72a-6b3c2e756849
-- title:
--   Transport a named-register oracle circuit to the standard ancilla register
-- statement:
--   A public layout identifies the named work register with an ancilla register times the system. For every list of steps on the named register and chosen ancilla basis state, there is an oracle circuit on the standard finite ancilla register. It has the same number of calls, and its zero-ancilla signal block is the named circuit's signal block at the chosen basis state. The underlying reindexing carries unitary evaluations to unitary evaluations and preserves every query placement.
-- source:
--   Auxiliary construction for https://arxiv.org/abs/2609.40073v1, Assumption 2.1, p. 10, and standard LCU.

import Mathlib
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix TransducerLCU

theorem TransducerLCU.packNamedCircuit
    (ι A Sys R : Type) (X : ι → Type)
    [Fintype A] [DecidableEq A] [Fintype Sys] [DecidableEq Sys] [Fintype R] [DecidableEq R]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (a0 : A) (layout : A × Sys ≃ R) (steps : List (Step ι X R)) :
    ∃ C : OracleCircuit ι X Sys,
      C.queryCount = steps.countP OracleCircuit.Step.isCall ∧
      ∀ O : ∀ i, Matrix (X i) (X i) ℂ,
        let U := steps.foldl (fun acc step => OracleCircuit.stepMatrix O step * acc) 1
        (C.eval O ∈ Matrix.unitaryGroup _ ℂ ↔ U ∈ Matrix.unitaryGroup _ ℂ) ∧
        blockOf (C.eval O) 0 = U.submatrix (fun i => layout (a0, i))
          (fun i => layout (a0, i)) := by sorry
