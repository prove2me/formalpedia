-- Prove2me | Theorems.hex_1e.hex_09.Thm_ssc_tm_copy_word
-- name    : ssc_tm_copy_word
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:54.002581+00:00
-- url     : https://prove2.me/theorems/1e0999a8-c69c-546e-8f6d-b260751e93ad
-- title:
--   A finite-control TM copies full encoded input words
-- statement:
--   A single four-symbol TM duplicates every word without blanks, including all its internal separators, in exactly n(2n+6)+1 transitions inside 2n+2 cells. Both the original and an arbitrary outside context are preserved; the machine halts at the copy.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, TM subroutine for preparing input-vertex queries

import Definitions.hex_95.hex_4a.Def_SscCopy

theorem ssc_tm_copy_word (word left right : List Ssc.Symbol) (base : ℤ) (nonblank : Ssc.Symbol.blank∉word) :
    let n := word.length
    let done := Ssc.copyCfg 8 .blank (.blank::word.reverse++left) (word++right) (base+n+1)
    Ssc.Segment Ssc.copyMachine base (base+2*n+1)
      (Ssc.copyCfg 0 .blank left (word++ .blank::List.replicate n .blank++right) base) (n*(2*n+6)+1) done ∧
      Turing.TM0.step Ssc.copyMachine done.1=none := by sorry
