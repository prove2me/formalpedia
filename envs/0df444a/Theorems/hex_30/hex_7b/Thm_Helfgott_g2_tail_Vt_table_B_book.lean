-- Prove2me | Theorems.hex_30.hex_7b.Thm_Helfgott_g2_tail_Vt_table_B_book
-- name    : Helfgott.g2_tail_Vt_table_B_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T14:27:52.11243+00:00
-- url     : https://prove2.me/theorems/307b0f2b-8fc2-578b-8ff8-3fecc90d217d
-- title:
--   G2 tail walk: $V$ at $3333$ and $5000$
-- statement:
--   [H, (5.31)] In the G2 tail bound the Cauchy--Schwarz weight is $\lambda(k)=2^{\lfloor \log_2 V(k)/2\rfloor}$ and the companion quotient is $\lfloor V(k)/\lambda(k)\rfloor$, where $V(k)=c_P+100001\cdot 10^{15}-10^{24}\sum_{j<k}m(j)^2\log(1-1/j)$ and $c_P=814940993196246650988643$. Two grid points $k=\lfloor 10^4/n\rfloor$ lie between $2500$ and $5000$, namely $k=3333$ and $k=5000$. The theorem records the exact values of $V$ there.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1, estimate (5.31) (G2Tail computation)

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore

namespace Helfgott

open TernaryGoldbach.MinorArcs.G2TailNum

theorem g2_tail_Vt_table_B_book :
    ([3333, 5000]).map (fun k => Vt k) = [105868680692918041953, 103007029999753621020] := by sorry

end Helfgott
