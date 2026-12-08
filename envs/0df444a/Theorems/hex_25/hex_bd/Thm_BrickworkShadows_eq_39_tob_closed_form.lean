-- Prove2me | Theorems.hex_25.hex_bd.Thm_BrickworkShadows_eq_39_tob_closed_form
-- name    : BrickworkShadows.eq_39_tob_closed_form
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:20.450298+00:00
-- url     : https://prove2.me/theorems/25bd1fc7-3541-5405-b13f-ca1755f519d0
-- title:
--   Eq. (39) — closed form of $t_{ob}(m)$ and $15^{-l}t_{ob}(2l+2)/(2\sqrt5)^{2l+2}=\Sigma_{ob}(2l+2)$
-- statement:
--   For $m=2l+2$ with $l\ge1$: $t_{ob}(m)=\frac{6^{m/2}}{6\sqrt{41}}\big((25-3\sqrt{41})(\sqrt{41}+5)^{m/2}+(-1)^{m/2+1}(25+3\sqrt{41})(\sqrt{41}-5)^{m/2}\big)$, and hence $15^{-l}\,t_{ob}(m)/(2\sqrt5)^m=\Sigma_{ob}(m)$ ("this shows Eq. (11) for each subcircuit").
--
--   Differences from the source:
--   - encoding: t_ob(m), m = 2l + 2 → tOB (l + 1), l ≥ 1; complex trace equated to the real closed form; reason: Lean convention; same values
-- source:
--   arXiv:2211.09835v2, Eq. (39), p. 10

import Mathlib
import Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Eq. (39), p. 10: for `m = 2l + 2` with `l ≥ 1`,
`t_ob(m) = (6^{m/2}/(6√41))((25 − 3√41)(√41 + 5)^{m/2} + (−1)^{m/2+1}(25 + 3√41)(√41 − 5)^{m/2})`,
and hence `15^{−l} t_ob(m)/(2√5)^m = Σ_ob(m)` ("this shows Eq. (11) for each subcircuit"). Here
`tOB (l + 1) = t_ob(2l + 2)`. -/
theorem eq_39_tob_closed_form (l : ℕ) (hl : 1 ≤ l) :
    tOB (l + 1) = (((6 : ℝ) ^ (l + 1) / (6 * Real.sqrt 41) *
        ((25 - 3 * Real.sqrt 41) * (Real.sqrt 41 + 5) ^ (l + 1) +
          (-1) ^ (l + 2) * (25 + 3 * Real.sqrt 41) * (Real.sqrt 41 - 5) ^ (l + 1)) : ℝ) : ℂ) ∧
    tOB (l + 1) / (((15 : ℝ) ^ l * (2 * Real.sqrt 5) ^ (2 * l + 2) : ℝ) : ℂ) =
      (sigmaOB (2 * l + 2) : ℂ) := by sorry

end BrickworkShadows
