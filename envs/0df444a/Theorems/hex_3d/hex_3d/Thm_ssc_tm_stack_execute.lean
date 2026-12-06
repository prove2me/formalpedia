-- Prove2me | Theorems.hex_3d.hex_3d.Thm_ssc_tm_stack_execute
-- name    : ssc_tm_stack_execute
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:58.736726+00:00
-- url     : https://prove2.me/theorems/3d3d284c-9eec-52a4-8589-bfb3e37cf69f
-- title:
--   Run a stack program from its raw input through its output
-- statement:
--   For a blank-free word of length n the compiler reads the raw symbols and returns stack zero with a separator at the halting head. T instructions with packed length at most B and k+1 stacks require at most 3n(n+1)+8n+3k+8+8(B+1)T single-tape transitions and at most 2n+B+3 tape cells.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, single-tape implementation of the algorithms in Sections 3–5 and Appendix A

import Definitions.hex_fb.hex_74.Def_SscStackIO

open Ssc Ssc.StackCode

theorem ssc_tm_stack_execute {k B T : ℕ} {Q : Type} [Fintype Q]
    (P : Program (k+1) Q) (entry finish : Q) (word : List Symbol) (out : Banks (k+1))
    (good : Symbol.blank∉word) (halt : P finish=.halt)
    (run : Run P B (entry,initialBanks k word) T (finish,out)) :
    ∃ t ≤ 3*word.length*(word.length+1)+8*word.length+3*k+8+8*(B+1)*T,
      HaltsUsing (compile P entry) word (fun bits => bits=out 0) t (2*word.length+B+3) := by sorry
