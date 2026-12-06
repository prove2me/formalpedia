-- Prove2me | Theorems.hex_1a.hex_95.Thm_ssc_tm_fill_track
-- name    : ssc_tm_fill_track
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:12.135494+00:00
-- url     : https://prove2.me/theorems/1a950bdc-22ab-5dac-901b-7f40a07c7260
-- title:
--   Initialize the query's protected work track in linear transition count
-- statement:
--   For a nonblank word of length n on alternate cells, a 28-state TM copies it into adjacent work cells, returns to the first copied symbol, and halts after exactly 5n+3 transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Computation model, vertex-query preparation

import Definitions.hex_02.hex_76.Def_SscFillTrack

theorem ssc_tm_fill_track (word : List Ssc.Symbol) (clean : Ssc.Symbol.blank∉word) :
    let initial := Ssc.fillCfg 0 .blank [] (Ssc.queryTrack word) 0
    let finish := ((⟨Ssc.fillLabel 6 .blank,Ssc.filledTape word⟩ : Ssc.Cfg 27),(1:ℤ))
    Ssc.Segment Ssc.fillMachine (-1) (2*(word.length:ℤ)+1) initial (5*word.length+3) finish ∧
      Turing.TM0.step Ssc.fillMachine finish.1=none := by sorry
