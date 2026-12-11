-- Prove2me | solution 2 for AllRLorentzKKTHamming.hamming_k14_beats_higman_sims
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:48:16.969681+00:00
-- url     : https://prove2.me/submissions/08f9c347-3839-4bd1-8f49-a79ad21bbeb1

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    let k := 14
    let eval (j : Nat) :=
      733 * krawtchoukRow k 10 j - 1000 * krawtchoukRow k 12 j + 909 * krawtchoukRow k 14 j
    let tot := (List.range (k + 1)).foldl (fun acc j => acc + binom k j * (eval j) ^ 2) 0
    let sm  := (List.range (k + 1)).foldl (fun acc j =>
      let v := eval j; if v < 0 then acc + binom k j * v ^ 2 else acc) 0
    16 * tot < 25 * sm := by decide
