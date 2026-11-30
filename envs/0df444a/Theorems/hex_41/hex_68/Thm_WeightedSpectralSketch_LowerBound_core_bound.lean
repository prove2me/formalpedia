-- Prove2me | Theorems.hex_41.hex_68.Thm_WeightedSpectralSketch_LowerBound_core_bound
-- name    : WeightedSpectralSketch.LowerBound.core_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:04.868148+00:00
-- url     : https://prove2.me/theorems/41681262-3e04-5aea-a8d1-1db5d20536db
-- title:
--   Expected truncated leverage bound for the anchored hard instance
-- statement:
--   Let $t\ge1$, $b=(10^8+1)t+1$, $\ell=10^7b^4$ and $n=2\ell b$. Consider the anchored template of Section 6.1: $\ell b$ anchor slots and $\ell$ ring blocks of $b$ slots, with the query slots the last slots of blocks $0$ and $\ell/2$, and a uniformly random labeling $\pi$ of the slots by the $n$ vertices. Let $q=xy$ be the query edge and $w$ the anchored base weights (12). For every fixed sketch matrix $A\in\mathbb R^{N\times\binom n2}$ with
--   $$N\le10^{-12}\,n\,t,$$
--   we have
--   $$\mathbb E_\pi\Big[\min\Big\{1,\mathrm{lev}_{a_q}\big((A\,\mathrm{diag}(w))_{-q}\big)\Big\}\Big]<\frac1{100}.$$
--
--   Together with Lemma 6.1 this proves Theorem 1.1. The proof combines Lemmas 5.2 and 6.2–6.5.
--
--   **Formalization Note** The labeling is a uniform bijection `AnchSlot ℓ b ≃ V`, the query edge is the published `anchQuery`, the base weights are `anchBaseWeight`, and the leverage score is over the columns `w_e a_e` with `e ≠ q`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, pp. 26–27, proof of Theorem 1.1

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor

open MeasureTheory Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound

/-- Proof of Theorem 1.1, pp. 26–27 (the expected truncated leverage bound (13)): let `t ≥ 1`,
`b = (10⁸ + 1) t + 1`, `ℓ = 10⁷ b⁴` and `n = 2 ℓ b`, and let the query slots be the spare slots
`(0, b - 1)` and `(ℓ/2, b - 1)`. For every fixed sketch matrix `A` of dimension
`N ≤ 10⁻¹² n t` on the `n` vertices of the anchored template,
`E_π[min{1, lev_{a_q}((A diag(w))_{-q})}] < 1/100` with the base weights (12). -/
theorem core_bound {t ℓ b : ℕ} [NeZero ℓ] (ht : 0 < t) (hb : b = t + 10 ^ 8 * t + 1)
    (hℓ : ℓ = 10 ^ 7 * b ^ 4) {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 2 * (ℓ * b)) (jx jy : Fin b) (hjx : (jx : ℕ) = b - 1)
    (hjy : (jy : ℕ) = b - 1) {N : ℕ} (A : Matrix (Fin N) (EdgeSlot V) ℝ)
    (hN : (N : ℝ) ≤ (2 * (ℓ * b) : ℕ) * (t : ℝ) / 10 ^ 12) :
    avg (fun π : AnchSlot ℓ b ≃ V =>
      (min 1 (lev (fun e : {e : EdgeSlot V // e.1 ≠ anchQuery π jx jy} =>
          anchBaseWeight ℓ b π e.1 • Aᵀ e.1)
        (colS A (anchQuery π jx jy)))).toReal) < 1 / 100 := by sorry

end WeightedSpectralSketch.LowerBound
