-- Prove2me | Theorems.hex_47.hex_0b.Thm_CoherentZThreshold_eq_101_102
-- name    : CoherentZThreshold.eq_101_102
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:35.300923+00:00
-- url     : https://prove2.me/theorems/470beccc-6a89-5f4d-b3fb-c13bfa797d66
-- title:
--   Eqs. (101)–(102): $\sum_s|\hat f_\alpha(s)|^2=1$ and $\|g_{\alpha,\beta}\|_A\le1$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For every $\alpha\in\mathbb F_2^k$, $\sum_{\mathbf s}|\hat f_\alpha(\mathbf s)|^2=1$ (101), and for all $\alpha,\beta$, $\|g_{\alpha,\beta}\|_A\le1$ (102).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eqs. (101)–(102), p. 11

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eqs. (101)–(102)** (p. 11). Parseval for the phases: `Σ_s |f̂_α(s)|² = 1` for every `α`, and
`‖g_{α,β}‖_A ≤ 1` for all `α, β`. -/
theorem eq_101_102 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ α : F2Vec k, ∑ s : F2Vec mX, ‖fourier (fPhase C θ α) s‖ ^ 2 = 1) ∧
    (∀ α β : F2Vec k, fourierOneNorm (gConv C θ α β) ≤ 1) := by sorry

end CoherentZThreshold
