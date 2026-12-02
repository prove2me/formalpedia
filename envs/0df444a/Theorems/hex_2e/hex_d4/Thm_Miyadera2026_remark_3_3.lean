-- Prove2me | Theorems.hex_2e.hex_d4.Thm_Miyadera2026_remark_3_3
-- name    : Miyadera2026.remark_3_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:32:22.121153+00:00
-- url     : https://prove2.me/theorems/2ed497c0-9004-526a-b79b-4891ad62e3e1
-- title:
--   Remark 3.3: the interior sum
-- statement:
--   With $\varphi=(1+\sqrt5)/2$ and $q_t=\varphi^2+1,\,-\varphi^2,\,-1$ according as $t\equiv0,1,2\pmod3$: $\sum_{t\ge1}\varphi^{-t}q_t=-3/2$, and $(\varphi^2+1)+2\cdot(-3/2)=\varphi^{-1}$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Remark 3.3

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem remark_3_3 :
    HasSum (fun t : ℕ => phi⁻¹ ^ (t + 1) *
        (if (t + 1) % 3 = 0 then phi ^ 2 + 1 else if (t + 1) % 3 = 1 then -phi ^ 2 else -1))
      (-3 / 2) ∧
    (phi ^ 2 + 1) + 2 * (-3 / 2 : ℝ) = phi⁻¹ := by sorry

end Miyadera2026
