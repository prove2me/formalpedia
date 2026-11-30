-- Prove2me | Theorems.hex_08.hex_df.Thm_Lax759944Proofs_GenericTimeSimulation_ramInTime_to_turingInPolynomialOverhead
-- name    : Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T11:31:59.24091+00:00
-- url     : https://prove2.me/theorems/08df31ab-c929-5d58-bdd0-4e77dee0feb9
-- title:
--   Simulating a word RAM by a Turing machine with polynomial bit overhead
-- statement:
--   Fix a word-RAM program and a polynomial bound on the widths needed by its inputs and outputs. There are a single Turing machine and polynomial word-width and time overheads. If the RAM run at the specified enlarged width halts in $t$ steps, the Turing machine transforms the binary encoding of the input into that of the same output in time polynomial in the input bit length plus $t$. The time bound applies to arbitrary halting runs, including runs of superpolynomial length.
-- source:
--   https://github.com/szymtor/RAM-TM/blob/134e398cef46599371df99f10c9007bc34ba3868/proofs/Lax759944Proofs/GenericTimeSimulation.lean#L109-L125

import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
open Lax759944.BinaryWordEncoding Polynomial Turing

namespace Lax759944Proofs.GenericTimeSimulation
theorem ramInTime_to_turingInPolynomialOverhead
    (program : Lax808846.Ram.Program) (wordBound : Polynomial ℕ) :
    ∃ (H : TM2ComputableAux Symbol Symbol)
        (widthOverhead timeOverhead : Polynomial ℕ),
      (∀ n, wordBound.eval n ≤ widthOverhead.eval n) ∧
        ∀ (input output : List ℕ) (time : ℕ),
          Lax759944.RamPolytime.FitsInWords (wordBound.eval (bitSize input))
              ((input.length :: input) ++ output) →
            Lax808846.Ram.RunsTo (widthOverhead.eval (bitSize input)) program
                (input.length :: input) output time →
              Nonempty (TM2OutputsInTime H.tm
                (List.map H.inputAlphabet.invFun (encode input))
                (some (List.map H.outputAlphabet.invFun (encode output)))
                (timeOverhead.eval (bitSize input + time))) := by sorry
end Lax759944Proofs.GenericTimeSimulation
