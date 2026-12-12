-- Prove2me | Theorems.hex_04.hex_ea.Thm_Helfgott_ramareMoebius_of_plattGRH_book3
-- name    : Helfgott.ramareMoebius_of_plattGRH_book3
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T09:53:33.02663+00:00
-- url     : https://prove2.me/theorems/04eab285-1554-5c78-ae0e-fd64294461f9
-- title:
--   Helfgott.ramareMoebius_of_plattGRH_book3
-- statement:
--   Helfgott's `mobius003` computation (Garald1/RSBounds): the Platt-GRH verification implies Ramare's bound $|\sum_{n\le x}\mu(n)/n| \le 0.03/\log x$ for all $x \ge 11815$.

import Mathlib
import Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
import Definitions.hex_c5.hex_14.Def_V2T66_RamareMoebiusDef

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace Helfgott

/-- Helfgott's `mobius003` (Garald1/RSBounds): `PlattGRH` implies `RamareMoebius`. -/
theorem ramareMoebius_of_plattGRH_book3 (h : TernaryGoldbach.PlattGRH) :
    TernaryGoldbach.RamareMoebius := by sorry

end Helfgott
