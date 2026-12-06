-- Prove2me | Theorems.hex_30.hex_8c.Thm_ssc_tm_stack_program
-- name    : ssc_tm_stack_program
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.442375+00:00
-- url     : https://prove2.me/theorems/308c9227-2925-56c5-bc72-a507b6994ada
-- title:
--   Simulate bounded Boolean stacks on one tape
-- statement:
--   A trace of T stack instructions with packed length at most B has an actual single-tape simulation of at most 8(B+1)T transitions. The physical head stays from position -1 to position B throughout the trace.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, single-tape implementation of the algorithms in Sections 3–5 and Appendix A

import Definitions.hex_10.hex_46.Def_SscStackMachine

open Ssc Ssc.StackCode

theorem ssc_tm_stack_program {k B T : ℕ} {Q : Type} (P : Program k Q) (N : Numbering k Q)
    {a b : Q × Banks k} (run : Run P B a T b) :
    ∃ t ≤ 8*(B+1)*T, Segment (machine P N) (-1) B (cfg N (.run a.1) [] (pack a.2) 0)
      t (cfg N (.run b.1) [] (pack b.2) 0) := by sorry
