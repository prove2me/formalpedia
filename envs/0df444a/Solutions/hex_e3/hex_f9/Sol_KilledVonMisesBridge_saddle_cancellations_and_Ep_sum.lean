-- Prove2me | solution 1 for KilledVonMisesBridge.saddle_cancellations_and_Ep_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:09:10.932475+00:00
-- url     : https://prove2.me/submissions/bbbf1a19-1e29-4790-a04a-0432d741914e

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (c0 s0 : Rat) :
    let C := 2 * c0 * c0 - 1
    let sinHalf := 2 * s0 * c0
    let m := -sinHalf / 2
    let N0 := 2 * C
    let D0 := (2 : Rat)
    let N_aa := -C
    let D_aa := (-1 : Rat)
    let N_ss := -5 * C - 2
    let D_ss := (-1 : Rat)
    let Nt_aa := -m
    let Nt_ss := -5 * m
    N0 - C * D0 = 0 ∧
    N_aa - C * D_aa = 0 ∧
    N_ss - C * D_ss = -2 * (4 * c0 * c0 - 1) ∧
    Nt_aa - m * D_aa = 0 ∧
    Nt_ss - m * D_ss = 2 * sinHalf ∧
    8 * c0 * c0 - (4 * c0 * c0 - 1) = 4 * c0 * c0 + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
