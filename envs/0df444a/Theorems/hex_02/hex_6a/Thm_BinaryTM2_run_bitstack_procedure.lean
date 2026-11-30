-- Prove2me | Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
-- name    : BinaryTM2.run_bitstack_procedure
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:43:07.08682+00:00
-- url     : https://prove2.me/theorems/026a0459-84b0-5c23-a220-bf86c5c63884
-- title:
--   Running certified bit-stack procedures on an ordinary Boolean multistack machine
-- statement:
--   A bit-stack procedure with binary encoders and polynomial budget $p$ yields one ordinary Boolean multistack TM2 that runs on input $x$ in at most $p(|x|)+1$ steps and returns the prescribed encoded output.
-- source:
--   OpenAI Lean bit-stack compiler for exact quantum factoring, public Apache-2.0 OAIQ222A001 and OAIQ222A003 bundles. This interface uses the OAILP procedure library.

import Mathlib
import Definitions.hex_26.hex_72.Def_OAILP_QF_BitStackProcedures
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTM2

theorem run_bitstack_procedure {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (P : OAI.ExactQuantumFactoring.BitStackProgram.Procedure ea eb f) :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ x,
      HMBinPacking.OutputsWithin M (ea x) (eb (f x)) (P.bound.eval (ea x).length + 1) := by sorry

end BinaryTM2
