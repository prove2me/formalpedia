-- Prove2me | Theorems.hex_20.hex_d6.Thm_HKOT23_BHH_safeMixingWindow_polynomial_factor
-- name    : HKOT23.BHH.safeMixingWindow_polynomial_factor
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:28:40.730907+00:00
-- url     : https://prove2.me/theorems/20d6501f-1985-5c2f-82eb-3244b395410b
-- title:
--   The enlarged logarithmic window preserves a polynomial short-chain factor
-- statement:
--   For every natural number $r\ge1$, define $\ell=\operatorname{safeMixingWindow}(r)=6\lceil\log_2(2r)\rceil$. Then
--   $$5^\ell\le(4r)^{18}.$$
--
--   This keeps the short-chain exponential factor polynomial in the moment order after enlarging the overlap window.
-- source:
--   Local proved source: [Solutions/HKOT23BHHWindowBudget.lean, lines 45–63](/home/krivi/internship/lean/Solutions/HKOT23BHHWindowBudget.lean:45) (source module Solutions.HKOT23BHHWindowBudget). BHH16 Lemma 19 short-chain factor, with the enlarged logarithmic window used in this formalization; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safeMixingWindow_polynomial_factor {r : ℕ} (hr : 0 < r) :
    5^HKOT23.BHH.safeMixingWindow r ≤ (4*r)^18 := by sorry
