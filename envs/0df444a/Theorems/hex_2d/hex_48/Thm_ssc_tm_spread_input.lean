-- Prove2me | Theorems.hex_2d.hex_48.Thm_ssc_tm_spread_input
-- name    : ssc_tm_spread_input
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:25.739807+00:00
-- url     : https://prove2.me/theorems/2d48e514-72f1-541d-80ab-312fe5b5215c
-- title:
--   Prepare two complete tape tracks from an ordinary input
-- statement:
--   On every blank-free n-symbol input the finite-control TM creates a preserved copy and a work copy on alternating cells in exactly 3n(n+1)+2n+3 transitions, staying inside an interval of width 2n+3. The machine returns to the first work cell.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, work tape preparation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5a.hex_d0.Def_SscSpreadTape

theorem ssc_tm_spread_input (word : List Ssc.Symbol) (valid : Ssc.Symbol.blank∉word) :
    let n := word.length
    let endCfg : Ssc.Cfg 159 × ℤ := (⟨Ssc.spreadLabel 9 .blank .blank,Ssc.filledTape word⟩,1-(n:ℤ))
    Ssc.Segment Ssc.spreadMachine (-(n:ℤ)-1) (n+1) ((Turing.TM0.init word : Ssc.Cfg 159),0)
      (3*n*(n+1)+2*n+3) endCfg ∧ Turing.TM0.step Ssc.spreadMachine endCfg.1=none := by sorry
