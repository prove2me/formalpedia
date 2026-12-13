-- Prove2me | Theorems.hex_26.hex_4b.Thm_SqueezeSense_lemma_32
-- name    : SqueezeSense.lemma_32
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:39.676611+00:00
-- url     : https://prove2.me/theorems/264b7cdf-9844-5475-80e5-26c55950036c
-- title:
--   Lemma 32 — average $L^2$ norm of the non-zero Walsh coefficients
-- statement:
--   Let $u$ be a node of the $T$-time tree with $t=\tau(u)\ge2$, with local laws $p^{(u)}_\xi=\mathcal N[(a\cdot\xi,b\cdot\xi),\mathbb 1_2/(10z^2)]$ and Walsh coefficients $A^{(u)}_\sigma(y)=\mathbb E_\xi(-1)^{\xi\cdot\sigma}p^{(u)}_\xi(y)$. Then
--   $$\mathbb E_{\sigma\in\{0,1\}^t,\ \sigma\neq0}\big\|A^{(u)}_\sigma\big\|_2\le\sqrt{\frac5\pi}\,\frac{z}{2^{t/2}}.$$
--
--   Differences from the source:
--   - encoding: a node u of the T-time tree with τ(u) = t ≥ 2 and its local laws → arbitrary rotation coefficients a, b ∈ ℝ^t with a_j² + b_j² ≤ 1 (the data of such a node) and the local laws they define; reason: the local quantities of such a node depend only on (t, a, b)
--   - encoding: ‖·‖₁, ‖·‖₂ on ℝ² → Mathlib eLpNorm with p = 1, 2 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norms
-- source:
--   arXiv:2609.38678v1, Lemma 32, p. 76

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 32: for a node `u` of the `T`-time tree with `t = τ(u) ≥ 2` (rotation coefficients with
`a_j² + b_j² ≤ 1`), `E_{σ∈{0,1}^t, σ≠0} ‖A_σ^{(u)}‖₂ ≤ √(5/π) z / 2^{t/2}`, where
`A_σ^{(u)}(y) = E_ξ (-1)^{ξ·σ} N[(a·ξ, b·ξ), 1₂/(10z²)](y)` and `‖·‖₂` is the `L²(ℝ²)` norm. -/
theorem lemma_32 (z : ℝ) (hz : 1 ≤ z) (t : ℕ) (ht : 2 ≤ t) (a b : Fin t → ℝ) (hab : ∀ j, a j ^ 2 + b j ^ 2 ≤ 1) :
    avgNonzero (T := t) (fun σ => eLpNorm (walsh (pParity (vz z) a b) σ) 2 volume) ≤
      ENNReal.ofReal (Real.sqrt (5 / Real.pi) * z / (2 : ℝ) ^ ((t : ℝ) / 2)) := by sorry

end SqueezeSense
