-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm06_Bn_long_scalars_gt_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:20:27.837135+00:00
-- url     : https://prove2.me/submissions/b386eeb5-9c15-4d65-b536-033aebc9d041

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    3 * n - 7 > n - 2 ∧ 5 * n - 8 > n - 2 ∧ 3 * n - 1 > n - 2 ∧ 5 * n - 4 > n - 2 := by
  omega
