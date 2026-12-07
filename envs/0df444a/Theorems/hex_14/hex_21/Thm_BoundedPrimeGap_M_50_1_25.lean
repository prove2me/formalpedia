-- Prove2me | Theorems.hex_14.hex_21.Thm_BoundedPrimeGap_M_50_1_25
-- name    : BoundedPrimeGap.M_50_1_25
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-07T13:25:31.25507+00:00
-- url     : https://prove2.me/theorems/1421a753-1fff-527d-8508-5cd3e344c09c
-- title:
--   Theorem 3.13(i) — $M_{50,1/25} > 4.0043$
-- statement:
--   The variational lower bound $M_{50,1/25}>4.0043$: the supremum of $\sum_{i=1}^{50}J_{i,24/25}(F)/I(F)$ over nonzero $F$ supported on $\frac{26}{25}\mathcal R_{50}$ exceeds $4.0043$. The paper proves this by a computer-assisted construction in Sections 7.2–7.3; the inequality is strict.
-- source:
--   D.H.J. Polymath 2014, arXiv:1407.4897v4, https://arxiv.org/abs/1407.4897, Theorem 3.13(i)

import Mathlib
import Definitions.hex_21.hex_75.Def_BoundedPrimeGap_definitions

namespace BoundedPrimeGap

theorem M_50_1_25 : (4.0043 : ℝ) < M 50 (1 / 25 : ℝ) := by
  sorry

end BoundedPrimeGap
