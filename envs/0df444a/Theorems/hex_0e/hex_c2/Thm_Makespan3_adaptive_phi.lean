-- Prove2me | Theorems.hex_0e.hex_c2.Thm_Makespan3_adaptive_phi
-- name    : Makespan3.adaptive_phi
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T15:52:27.392899+00:00
-- url     : https://prove2.me/theorems/0ec28c7e-d5dd-5548-a46b-7300c2f9e20f
-- title:
--   Adaptive locking: the eight-job value is at least H on [t, 0.201]
-- statement:
--   With $w,t,Y,Z(m),b(m)$ as in the eight-job lemma and $\varphi(m)=\tfrac32+m+b(1-m-Y+(t-\tfrac12)Z)$, we have $\varphi(m)\ge H=1+w/(1+w)$ for $t\le m\le 201/1000$. Equality holds at $m=t$ and $\varphi'>1/100$ on the interval.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem adaptive_phi (w : ℝ) (hw : RootW w) (m : ℝ) (hm1 : 1 - w ≤ m) (hm2 : m ≤ 201/1000) :
    1 + w/(1+w) ≤ 3/2 + m + (2*w - 1) / (2*w*(w*(1+w)) - m*(1+w)/(1-m)) *
      (1 - m - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m))) := by sorry

end Makespan3
