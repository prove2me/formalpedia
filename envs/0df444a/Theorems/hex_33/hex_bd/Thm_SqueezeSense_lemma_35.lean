-- Prove2me | Theorems.hex_33.hex_bd.Thm_SqueezeSense_lemma_35
-- name    : SqueezeSense.lemma_35
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:54.037579+00:00
-- url     : https://prove2.me/theorems/33bd569f-fab4-5b13-b886-752e421b5c63
-- title:
--   Lemma 35 — local factor bound for $\tau(u)\ge2$
-- statement:
--   For a node $u$ of the $T$-time tree with $\tau(u)\ge2$,
--   $$\big\|f^{(u)}\big\|_1\le\exp\Big(-\frac{e^{-3z^2}\,\tau(u)}{90}\Big).$$
--
--   Differences from the source:
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, b ∈ ℝ^t with a_j² + b_j² ≤ 1 (the data of such a node) and the local laws they define; reason: the local quantities of such a node depend only on (t, a, b)
--   - encoding: ‖·‖₁, ‖·‖₂ on ℝ² → Mathlib eLpNorm with p = 1, 2 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norms
-- source:
--   arXiv:2609.38678v1, Lemma 35, p. 79

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 35: for a node `u` with `τ(u) = t ≥ 2`, `‖f^{(u)}‖₁ ≤ exp(-e^{-3z²} τ(u)/90)`. -/
theorem lemma_35 (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    eLpNorm (localF (pParity (vz z) a b)) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-3 * z ^ 2)) * t / 90)) := by sorry

end SqueezeSense
