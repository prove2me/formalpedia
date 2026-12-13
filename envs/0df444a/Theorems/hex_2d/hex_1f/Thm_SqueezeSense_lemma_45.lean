-- Prove2me | Theorems.hex_2d.hex_1f.Thm_SqueezeSense_lemma_45
-- name    : SqueezeSense.lemma_45
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:48.308488+00:00
-- url     : https://prove2.me/theorems/2d1faa4d-2a23-5a02-ab71-f5fd3dac31d5
-- title:
--   Lemma 45 — Walsh coefficients at a node with $\tau(u)\ge2$ (CV Hypothesis Testing)
-- statement:
--   Let $u$ be a node of the $T$-time tree with $t=\tau(u)\ge2$ and amplitude-averaged local laws (H107). Then for every $\sigma\in\{0,1\}^t$,
--   $$\big\|A^{(u)}_\sigma\big\|_1\le\exp\Big(-\frac{e^{-25z^2}}{30}\,|\sigma|\Big).$$
--
--   Differences from the source:
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, d ∈ ℝ^t with a_j² + d_j² ≤ 1 (the data of such a node) and the amplitude-averaged local laws (H107) they define; reason: the local quantities of such a node depend only on (t, a, d)
--   - encoding: ‖·‖₁ on ℝ² → Mathlib eLpNorm with p = 1 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norm
-- source:
--   arXiv:2609.38678v1, Lemma 45, p. 91

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 45: for a node `u` of the `T`-time tree with `t = τ(u) ≥ 2` (coefficients `a_j² + d_j² ≤ 1`)
and every `σ ∈ {0,1}^t`, the Walsh coefficient of the amplitude-averaged local laws (H107)
satisfies `‖A_σ^{(u)}‖₁ ≤ exp(-e^{-25z²} |σ| / 30)`. -/
theorem lemma_45 (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a d : Fin t → ℝ)
    (had : ∀ j, a j ^ 2 + d j ^ 2 ≤ 1) (σ : Fin t → Bool) :
    eLpNorm (walsh (pHT (vz z) a d) σ) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(Real.exp (-25 * z ^ 2)) * hw σ / 30)) := by sorry

end SqueezeSense
