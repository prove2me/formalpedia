-- Prove2me | Theorems.hex_43.hex_a9.Thm_ssc_tm_postprocess
-- name    : ssc_tm_postprocess
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.043826+00:00
-- url     : https://prove2.me/theorems/43a9295f-209e-5769-9009-46b2d5f10bfe
-- title:
--   Composing an arbitrary output Turing machine with the nonzero decoder
-- statement:
--   A uniform finite-state extension of any specified deterministic machine converts its output word of length $P$ into a single Boolean bit. From a halting run using $t$ transitions and $s$ tape cells, the composite halts after exactly $t+P+5$ transitions and uses at most $s+P+1$ cells.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, machine composition

import Definitions.hex_e3.hex_21.Def_SscPost

theorem ssc_tm_postprocess {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol)
    (answer : List Bool → Prop) (t space : ℕ) (run : Ssc.HaltsUsing M input answer t space) :
    ∃ bits : List Bool, answer bits ∧ Ssc.HaltsUsing (Ssc.withZeroTest M) input
      (fun output => output = [bits.any id]) (t+bits.length+5) (space+bits.length+1) := by sorry
