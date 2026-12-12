-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:20:48.837261+00:00
-- url     : https://prove2.me/submissions/00d24a45-3335-42b4-bb2e-0f5a3d488aab

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, solution n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]
