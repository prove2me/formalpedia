-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm23_F4_RG_efficiency_and_interior_peak
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:40.654886+00:00
-- url     : https://prove2.me/submissions/94ea341d-1455-40cc-8f76-77f1ff60ed1b

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    (1414213 : Int) * 1414213 < 2 * 1000000 * 1000000 ∧
    (1414214 : Int) * 1414214 > 2 * 1000000 * 1000000 ∧
    (1724847 : Int) * 1000 > 599 * 2878681 ∧
    (2539747 : Int) * 10000 > 6759 * 3757362 ∧
    (2539748 : Int) * 10000 < 6760 * 3757358 ∧
    (3001149 : Int) * 10000 > 6863 * 4372439 ∧
    (3175762 : Int) * 10000 > 6850 * 4636043 ∧
    (3175763 : Int) * 10000 < 6851 * 4636037 ∧
    (19 : Int) * 1000 < 396 * 48 ∧
    (1914457 : Int) * 1000 < 320 * 6000000 := by
  norm_num
