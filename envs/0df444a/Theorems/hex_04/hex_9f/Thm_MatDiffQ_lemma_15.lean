-- Prove2me | Theorems.hex_04.hex_9f.Thm_MatDiffQ_lemma_15
-- name    : MatDiffQ.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:26.75168+00:00
-- url     : https://prove2.me/theorems/049f33e8-972f-525d-8496-f35455a4a655
-- title:
--   Lemma 15 — time-dependent history-state norm (corrected: factor e²M/t in place of a)
-- statement:
--   Let $A$ be continuous on $[0,t]$ with $\|A(s)\|\le a$ there, $a>0$, $t>0$, $M=\lceil ta\rceil$, $R\in\mathbb N$, $W_A$ the transition matrix of $A$ and $N_A=R\|W_A(t,0)\phi\|^2+\sum_{m=R}^{R+M-1}\|W_A(t,t_{m+1-R})\phi\|^2$ ($t_k=kt/M$). Then $N_A\le R\|W_A(t,0)\phi\|^2+e^2\frac Mt\int_0^tds\,\|W_A(t,s)\phi\|^2$.
--
--   Differences from the source:
--   - correction: N_A ≤ R‖W_A(t,0)ϕ‖² + a ∫₀ᵗ ds ‖W_A(t,s)ϕ‖² (B20) → N_A ≤ R‖W_A(t,0)ϕ‖² + e²(M/t) ∫₀ᵗ ds ‖W_A(t,s)ϕ‖²; reason: P1: the printed bound is false — A ≡ −1, a = 1, t = 3 (M = 3), R = 1, ‖ϕ‖ = 1 gives N_A = e⁻⁶ + e⁻⁴ + e⁻² + 1 ≈ 1.156 > e⁻⁶ + (1 − e⁻⁶)/2 ≈ 0.501; the proof's last line (B25) gives e²(M/t)∫, matching Lemma 3
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - encoding: R ≥ 1 → any R ∈ ℕ; reason: the bound does not use R ≥ 1
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 15, p. 30

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 15** (Norm of history states in the time-dependent setting; arXiv:2605.16195v1,
p. 30), **corrected: factor `e²M/t` in place of `a`**. Let `A` be continuous on `[0,t]` with
`‖A(s)‖ ≤ a` there, `t > 0`, `M = ⌈ta⌉`, `R ∈ ℕ`, `W_A` the transition matrix of `A` and
`N_A = R‖W_A(t,0)ϕ‖² + ∑_{m=R}^{R+M−1} ‖W_A(t,t_{m+1−R})ϕ‖²` (B19), `t_k = kt/M`. Then
`N_A ≤ R‖W_A(t,0)ϕ‖² + e² (M/t) ∫₀ᵗ ds ‖W_A(t,s)ϕ‖²` (the proof's own (B25)). -/
theorem lemma_15 {ι : Type} [Fintype ι] [DecidableEq ι] (A : ℝ → Matrix ι ι ℂ) (a t : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hA : MatContOn A (Set.Icc 0 t))
    (hAa : ∀ s ∈ Set.Icc 0 t, specNorm (A s) ≤ a) (R : ℕ) (W : ℝ → ℝ → Matrix ι ι ℂ)
    (hW : IsTransition A t W) (ϕ : ι → ℂ) :
    normHistT W t ⌈t * a⌉₊ R ϕ ≤
      R * vnorm (W t 0 *ᵥ ϕ) ^ 2 +
        Real.exp 2 * ((⌈t * a⌉₊ : ℝ) / t) * ∫ s in (0 : ℝ)..t, vnorm (W t s *ᵥ ϕ) ^ 2 := by sorry

end MatDiffQ
