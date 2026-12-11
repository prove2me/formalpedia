-- Prove2me | solution 1 for AllRLorentzKKTHamming.hamming_k14_beats_higman_sims
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:56.79035+00:00
-- url     : https://prove2.me/submissions/65b78ac1-675d-4465-9617-3e47ed9070e8

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let k := 14
    let eval (j : Nat) :=
      733 * krawtchoukRow k 10 j - 1000 * krawtchoukRow k 12 j + 909 * krawtchoukRow k 14 j
    let tot := (List.range (k + 1)).foldl (fun acc j => acc + binom k j * (eval j) ^ 2) 0
    let sm  := (List.range (k + 1)).foldl (fun acc j =>
      let v := eval j; if v < 0 then acc + binom k j * v ^ 2 else acc) 0
    16 * tot < 25 * sm := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
