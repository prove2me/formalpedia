-- Prove2me | Theorems.hex_19.hex_9b.Thm_AutobidInapprox_responsive_welfare_loss_safe_floor
-- name    : AutobidInapprox.responsive_welfare_loss_safe_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:36:36.420616+00:00
-- url     : https://prove2.me/theorems/199b2fa0-e275-5adf-9851-183ed3bc4dbb
-- title:
--   Responsive sequences with safe multipliers $\ge L$: welfare loss at most $(1-L/M)$ times revenue
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^T$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). Suppose every safe multiplier is at least $L>0$: $m_{\mathrm{safe},i}\ge L$ for all autobidders $i$. Write $\overline{\mathrm{Wel}}$ and $\overline{\mathrm{Rev}}$ for the average welfare and average revenue over the $T$ rounds. Then
--
--   $$
--   M\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\overline{\mathrm{Wel}}\Bigr)\;\le\;(M-L)\,\overline{\mathrm{Rev}} .
--   $$
--
--   The average welfare loss of the sequence is thus at most a $(1-L/M)$ fraction of its average revenue. In particular, if every safe multiplier equals the cap $M$, the sequence achieves optimal average welfare. Unlike the approximation-ratio bound, this bound needs no slack term, since it does not use the time-average RoS constraints.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 Items 1-2 (p. 21), Definition 4.1 Items 1-3 (pp. 18-19), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of responsive sequences with a safe-multiplier floor** (Definition 4.7, Items 1-2,
arXiv:2602.09110v1, p. 21, with the accounting of Proposition 2.6, p. 9, and Section A.1, p. 26). On
an instance with at least one autobidder and nonnegative values, let the sequence be an
`(α, β, μ)`-approximate responsive learning sequence of length `T` with every safe multiplier at least
`L > 0`. Then `M · (OPT − SeqWel) ≤ (M − L) · SeqRev`: the average welfare loss is at most a
`(1 − L/M)` fraction of the average revenue. -/
theorem responsive_welfare_loss_safe_floor {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (L : ℝ) (hL : 0 < L)
    (hfloor : ∀ i, L ≤ I.msafe μ i) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤ (I.M - L) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
