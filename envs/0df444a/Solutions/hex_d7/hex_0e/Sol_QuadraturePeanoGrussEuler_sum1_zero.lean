-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:19:41.89574+00:00
-- url     : https://prove2.me/submissions/8eb970b6-9ec8-4bab-9ac4-8fc27be97033

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, solution n]
