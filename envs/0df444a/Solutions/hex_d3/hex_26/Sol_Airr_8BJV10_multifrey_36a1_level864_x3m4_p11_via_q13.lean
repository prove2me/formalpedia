-- Prove2me | solution 1 for Airr_8BJV10.multifrey_36a1_level864_x3m4_p11_via_q13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:36:47.117574+00:00
-- url     : https://prove2.me/submissions/cad874e8-2cd2-443f-b615-e2c89d71d2bf

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    ∀ x y : Fin 13, (x.val ^ 3 + y.val ^ 6) % 13 ≠ 0 →
      let B := (y.val * y.val) % 13
      let A := (y.val ^ 3) % 13
      let t1 := ellTrace 13 ((3 * x.val * B) % 13) ((13 + B ^ 3 % 13 - x.val ^ 3 % 13) % 13)
      let t2 := ellTrace 13 ((12 * x.val) % 13) ((3 * A) % 13)
      ¬((t1 - 2) % 11 = 0 ∧ (t2 - 1) % 11 = 0) := by
  decide
