-- Prove2me | Theorems.hex_28.hex_fd.Thm_DaviesMFHeis_lemma_D_6
-- name    : DaviesMFHeis.lemma_D_6
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:33.032678+00:00
-- url     : https://prove2.me/theorems/28fdb704-3874-5d35-b7ab-55269dfd3172
-- title:
--   Lemma D.6 — sums of a piecewise-monotone non-negative function over separated points are bounded by $\Delta^{-1}\int h+(d+1)\max h$
-- statement:
--   **Lemma D.6.** Let $h:[0,1]\to\mathbb R$ be non-negative and continuously differentiable, and suppose $[0,1]$ splits into $d+1$ consecutive closed intervals on each of which $h$ is monotone (i.e. $h'$ changes sign at most $d$ times). Let $x_1<\dots<x_N$ be points of $[0,1]$ whose pairwise distances are at least $\Delta>0$ ($\Delta$ the minimum distance). Then for all $j\le\ell$,
--
--   $$\sum_{i=j}^{\ell}h(x_i)\ \le\ \Delta^{-1}\int_{x_j}^{x_\ell}h(y)\,dy+(d+1)\max_{x\in[x_j,x_\ell]}h(x).$$
--
--   It replaces sums over spins by integrals without derivative-dependent error terms.
--
--   Differences from the source:
--   - reading: 'the derivative of h changes sign no more than d times on [0,1]' → [0,1] = [t_0,t_1] ∪ … ∪ [t_d,t_{d+1}] (0 = t_0 ≤ … ≤ t_{d+1} = 1) with h monotone on each piece; reason: this is how the proof uses the hypothesis ('Partition [0,1] into (d+1) intervals so that h is monotone on each interval')
--   - encoding: Δ := min_{i≠j} |x_i − x_j| → any Δ > 0 with Δ ≤ |x_i − x_j| for i ≠ j; reason: the right-hand side decreases in Δ, so the statement for the minimum distance is the strongest one and implies the others; for N = 1 the minimum is undefined
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.6, p. 40

import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set

namespace DaviesMFHeis

/-- **Lemma D.6** (p. 40). Let `h : [0,1] → ℝ` be non-negative and continuously differentiable, with
`[0,1]` split into `d + 1` consecutive intervals on each of which `h` is monotone (`h'` changes sign at
most `d` times), and let `x_1 < ⋯ < x_N` in `[0,1]` have pairwise distances at least `Δ > 0` (`Δ` the
minimum distance). Then for `j ≤ ℓ`,
`∑_{i=j}^{ℓ} h(x_i) ≤ Δ^{−1} ∫_{x_j}^{x_ℓ} h(y) dy + (d+1) max_{x ∈ [x_j, x_ℓ]} h(x)`. -/
theorem lemma_D_6 (h : ℝ → ℝ) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hC : ContDiffOn ℝ 1 h (Icc 0 1)) (d : ℕ) (t : Fin (d + 2) → ℝ) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (d + 1)) = 1) (htm : Monotone t)
    (hmono : ∀ k : Fin (d + 1), MonotoneOn h (Icc (t k.castSucc) (t k.succ)) ∨
      AntitoneOn h (Icc (t k.castSucc) (t k.succ)))
    (N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔx : ∀ i j, i ≠ j → Δ ≤ |x i - x j|) (j l : Fin N) (hjl : j ≤ l) :
    ∑ i ∈ Finset.Icc j l, h (x i) ≤
      Δ⁻¹ * ∫ y in x j..x l, h y + (d + 1) * sSup (h '' Icc (x j) (x l)) := by sorry

end DaviesMFHeis
