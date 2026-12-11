-- Prove2me | solution 1 for QuantumBiologicalClocks.T29_n3_asymmetric_tridiag_beats_79_tenths
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:47.275611+00:00
-- url     : https://prove2.me/submissions/23bb3308-4ad7-4ada-9962-65fedee9ec93

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem solution :
    let u : Int := 21
    let v : Int := 36
    let s : Int := 100
    let s2 := s * s
    let s4 := s2 * s2
    let u2 := u * u
    let u4 := u2 * u2
    let v2 := v * v
    let v4 := v2 * v2
    let num_base := 4 * u4 + u2 * s2 + 2 * v4
    let num := num_base * num_base
    let den := 16 * u4 * u4 + 32 * u4 * u2 * v2 + 8 * u4 * u2 * s2
             - 16 * u4 * v4 - 8 * u4 * v2 * s2 + u4 * s4
             + 8 * u2 * v4 * v2 - 2 * u2 * v4 * s2 + 4 * v4 * v4
    10 * num > 79 * den ∧ den > 0 := by
  intro u v s s2 s4 u2 u4 v2 v4 num_base num den
  simp only [u, v, s, s2, s4, u2, u4, v2, v4, num_base, num, den]
  norm_num
