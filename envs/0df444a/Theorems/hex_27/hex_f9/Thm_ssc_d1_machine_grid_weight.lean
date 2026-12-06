-- Prove2me | Theorems.hex_27.hex_f9.Thm_ssc_d1_machine_grid_weight
-- name    : ssc_d1_machine_grid_weight
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:38.946013+00:00
-- url     : https://prove2.me/theorems/27f9c105-71d8-583d-a392-9b1e13491a90
-- title:
--   One-tape evaluation of a sampled grid weight
-- statement:
--   A fixed deterministic Turing machine computes the value of the grid weight in the specified truncated extension at any supplied point. Its time and space are polynomial in the input length.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_4e.hex_68.Def_SscGridWeightMachine

open Ssc Ssc.D1

theorem ssc_d1_machine_grid_weight :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀ (a d k p : ℕ) (c h r : Grid a) (w : Fin (d+1)→Bool)
      (z : SampleBlock d k (p+1)),let input := (GridWeightMachine.input c h r w z).map Ssc.bit
      let low := RingCode.bitVector (p:=p+1) w
      let ops := RingCode.tower (t:=k) (p+1) low
      ∃ t≤(input.length+2)^D,HaltsUsing M input (fun out=>out=(TapeCodec.block d k (p+1)).write
        (ops.gridEvaluation (p+1) (RingCode.towerScalar low) c h r z)) t ((input.length+2)^D) := by sorry
