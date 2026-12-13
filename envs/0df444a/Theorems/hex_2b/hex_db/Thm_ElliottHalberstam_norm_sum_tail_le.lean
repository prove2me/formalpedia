-- Prove2me | Theorems.hex_2b.hex_db.Thm_ElliottHalberstam_norm_sum_tail_le
-- name    : ElliottHalberstam.norm_sum_tail_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:54:22.727266+00:00
-- url     : https://prove2.me/theorems/2bdbb07c-3b53-525c-81ee-50d56425d9c5
-- title:
--   Tails of Dirichlet series of periodic mean-zero sequences
-- statement:
--   Let $f : \mathbb{Z}/q \to \mathbb{C}$ with $\sum f = 0$, $|f| \le 1$, $j \in \mathbb{N}$, $\mathrm{Re}\,s \ge 1$, and $K \ge 0$ with $(2 + \log x)^j \le K\sqrt x$ for $x \ge 1$. Then for $1 \le N < M$,
--   $$\Big|\sum_{n=N+1}^{M-1}f(n)\,(\log n)^j n^{-s}\Big| \le q\cdot\frac{3(j + |s|)K}{\sqrt N}.$$
--
--   _Role:_ the tail estimate behind the bound for $L$-series of periodic sequences.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L256-L312

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_tail_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0) (h1 : ∀ i, ‖f i‖ ≤ 1) (j : ℕ)
    {s : ℂ} (hs : 1 ≤ s.re) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n‖
      ≤ q * (3 * (j + ‖s‖) * K / √(N : ℝ)) := by sorry
