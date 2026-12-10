-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm05_frobenius_beta_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:33:10.556821+00:00
-- url     : https://prove2.me/submissions/b066a35e-d18d-4a0a-9955-e48900a249b2

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_26.hex_8d.Thm_ImmanantHermiteWronskian_thm04_frobenius_alpha_pos

open ImmanantHermiteWronskian

theorem solution (d r : Nat) (hr : 1 ≤ r) : 0 < (frobBeta d r).num := by
  cases r with
  | zero => omega
  | succ k =>
    dsimp [frobBeta]
    have ha : 0 < (frobAlpha d k).num := thm04_frobenius_alpha_pos d k
    have hbd : 0 < (frobBeta d k).den := (frobBeta d k).den_pos
    have hterm : 0 < (frobAlpha d k).num * (frobBeta d k).den := Nat.mul_pos ha hbd
    omega
