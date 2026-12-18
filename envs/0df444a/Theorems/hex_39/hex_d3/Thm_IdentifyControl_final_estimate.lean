-- Prove2me | Theorems.hex_39.hex_d3.Thm_IdentifyControl_final_estimate
-- name    : IdentifyControl.final_estimate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:28.891725+00:00
-- url     : https://prove2.me/theorems/39d32334-032c-5075-af66-b4e0f3a3e7ab
-- title:
--   Final estimate of Theorem 6.2: $\frac14\ln|X|\,(k/\ell+m^*) < \frac{18}{25} m^*\ln|U|$ for $|U|\ge128$
-- statement:
--   Let $n \ge 128$ and $m \ge 6$ be integers, and put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$. Then
--
--   $$
--   \frac14 \ln\bigl(\ell\,(n+1)\bigr) \left( \frac{k}{\ell} + m \right) \;<\; \frac{18}{25}\, m \ln n.
--   $$
--
--   This is the closing estimate of the proof of Theorem 6.2, with $n = |U|$ the size of the Set Cover ground set and $m = m^*$ the minimum cover size. Since the gadget point set has $|X| = \ell(n+1)$ points, the left-hand side bounds the size of the cover found from a $\frac14 \ln|X|$-approximate identifying set. The inequality says that this cover is within a factor $\frac{18}{25} \ln |U| < \ln |U|$ of optimal.
--
--   The source states the estimate for $|U| > 32$ and $m^* > 5$, but it fails there: at $|U| = 33$, $m^* = 6$ the intermediate bound $\frac12(1 + \ln|U|)(m^* + 1) \approx 15.74$ exceeds $\frac{18}{25} \ln|U| \cdot m^* \approx 15.10$. This theorem proves the estimate in the corrected range $|U| \ge 128$, $m^* \ge 6$. The hardness argument only needs the estimate for large instances, so it is unaffected.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 19 (PDF 20), final display and 'which is less than 18/25 ln|U| m* for |U| > 32 and m* > 5' (range corrected to |U| >= 128, m* >= 6)

import Mathlib
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem final_estimate (n m : ℕ) (hn : 128 ≤ n) (hm : 6 ≤ m) :
    (1 / 4 : ℝ) * Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + m) <
      18 / 25 * Real.log n * m := by sorry

end IdentifyControl
