-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm23_F4_RG_efficiency_and_interior_peak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:11:34.568023+00:00
-- url     : https://prove2.me/submissions/bb6e5271-7578-43c1-851f-484b54891a93

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    -- sqrt(2) in (1.414213, 1.414214) => 3 - 3*sqrt(2)/2 in (0.878679, 0.878681)
    (1414213 : Int) * 1414213 < 2 * 1000000 * 1000000 ∧
    (1414214 : Int) * 1414214 > 2 * 1000000 * 1000000 ∧
    -- g = 1: eff > 0.599
    (1724847 : Int) * 1000 > 599 * 2878681 ∧
    -- g = 2: eff in (0.6759, 0.6760)
    (2539747 : Int) * 10000 > 6759 * 3757362 ∧
    (2539748 : Int) * 10000 < 6760 * 3757358 ∧
    -- g = 27/10: gap = 2 + 2.7*(3 - 3*sqrt(2)/2) < 4.372439 => eff > 3.001149 / 4.372439 > 0.6863
    (3001149 : Int) * 10000 > 6863 * 4372439 ∧
    -- g = 3: eff in (0.6850, 0.6851) < 0.6863
    (3175762 : Int) * 10000 > 6850 * 4636043 ∧
    (3175763 : Int) * 10000 < 6851 * 4636037 ∧
    -- Pure D4 efficiency 19/48 < 396/1000, root-length F4 < 320/1000
    (19 : Int) * 1000 < 396 * 48 ∧
    (1914457 : Int) * 1000 < 320 * 6000000 := by
  decide
