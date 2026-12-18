-- Prove2me | Theorems.hex_11.hex_e8.Thm_AdessoEoF_theorem_S2
-- name    : AdessoEoF.theorem_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:29.759595+00:00
-- url     : https://prove2.me/theorems/11e8bde5-f6dc-5d1d-ac4d-fa2dfddc6601
-- title:
--   Theorem S2 — geometric isotonic compression of a finite Schmidt spectrum
-- statement:
--   Let $c_0\ge c_1\ge\cdots\ge c_M\ge0$ with $\sum_{n=0}^Mc_n^2=1$ and $c_{M+1}=0$.
--
--   1. For $0<t<1$ there is a normalized sequence $\tilde c_0,\dots,\tilde c_M\ge0$ (with $\tilde c_{M+1}=0$) such that
--   $$
--   \tilde c_{n+1}\le t\tilde c_n,\qquad H(\tilde c^2)\le H(c^2),\qquad \sum_{n=0}^M(n+1)(t\tilde c_n-\tilde c_{n+1})^2\le\sum_{n=0}^M(n+1)\big((tc_n-c_{n+1})_+\big)^2,
--   $$
--   where $H(p)=-\sum_np_n\ln p_n$.
--   2. For $t=1$ the choice $\tilde c=c$ satisfies the three conditions.
--
--   The compression enforces the geometric ratio constraint without increasing entropy or the EPR functional.
--
--   Differences from the source:
--   - encoding: finite sequences $c_0..c_M$, $\tilde c_0..\tilde c_M$ with boundary value $0$ at $M+1$ → sequences on $\mathbb N$ vanishing beyond $M$; (S26) stated for every $n$; reason: for $n\ge M$ the condition (S26) reads $0\le t\tilde c_n$, which holds; same content
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Theorem S2, p. 8, Eqs. (S26)-(S28)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars

namespace AdessoEoF

/-- **Theorem S2 (geometric isotonic compression).** arXiv:2608.01909v3, Theorem S2, p. 8,
Eqs. (S26)–(S28). Let `c₀ ≥ c₁ ≥ ⋯ ≥ c_M ≥ 0` with `∑_{n=0}^M cₙ² = 1` and `c_{M+1} = 0`
(here `c` vanishes beyond `M`).
1. For `0 < t < 1` there is a normalized nonnegative `c̃₀, …, c̃_M` (`c̃` vanishing beyond `M`)
   with `c̃_{n+1} ≤ t c̃ₙ`, `H(c̃²) ≤ H(c²)` and
   `∑_{n=0}^M (n+1)(t c̃ₙ − c̃_{n+1})² ≤ ∑_{n=0}^M (n+1)((t cₙ − c_{n+1})_+)²`.
2. For `t = 1` the choice `c̃ = c` satisfies (S26), (S27) and (S28). -/
theorem theorem_S2 (M : ℕ) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hmono : ∀ n, n < M → c (n + 1) ≤ c n) (hzero : ∀ n, M < n → c n = 0)
    (hnorm : ∑ n ∈ Finset.range (M + 1), c n ^ 2 = 1) :
    (∀ t : ℝ, 0 < t → t < 1 →
      ∃ ct : ℕ → ℝ, (∀ n, 0 ≤ ct n) ∧ (∀ n, M < n → ct n = 0) ∧
        ∑ n ∈ Finset.range (M + 1), ct n ^ 2 = 1 ∧
        (∀ n, ct (n + 1) ≤ t * ct n) ∧
        ∑ n ∈ Finset.range (M + 1), Real.negMulLog (ct n ^ 2) ≤
          ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ∧
        ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (t * ct n - ct (n + 1)) ^ 2 ≤
          ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2) ∧
    ((∀ n, c (n + 1) ≤ 1 * c n) ∧
      ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ≤
        ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ∧
      ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (1 * c n - c (n + 1)) ^ 2 ≤
        ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (1 * c n - c (n + 1)) 0) ^ 2) := by sorry

end AdessoEoF
