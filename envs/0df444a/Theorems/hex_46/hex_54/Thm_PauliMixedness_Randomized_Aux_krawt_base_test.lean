-- Prove2me | Theorems.hex_46.hex_54.Thm_PauliMixedness_Randomized_Aux_krawt_base_test
-- name    : PauliMixedness.Randomized.Aux.krawt_base_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:41.270964+00:00
-- url     : https://prove2.me/theorems/4654d18c-ab24-568d-93c7-59364e8ba47b
-- title:
--   One run of KrawtCheck has error at most 1/4
-- statement:
--   Let $1\le k\le N$, $0<\Delta\le1$, $0<\beta\le1$ and $m=\lceil 400\sqrt{2\binom Nk}/(\beta\Delta)\rceil$. Draw two independent arrays $X_1,\dots,X_m$ and $Y_1,\dots,Y_m$ of i.i.d. samples from a distribution $p$ on $\mathbb F_2^N$ and put
--
--   $$W_k=\frac1{m^2}\sum_{a,b=1}^mK^{(N)}_k\big(d_H(X_a,Y_b)\big).$$
--
--   The base test of Algorithm 2 says YES when $W_k\ge\beta\Delta/50$. Then
--
--   1. if $p$ is uniform, $\Pr[\text{YES}]\le 1/4$;
--   2. if $p$ is $(\Delta,k,\beta)$-wise correlated, $\Pr[\text{YES}]\ge3/4$.
--
--   This is the Chebyshev part of the proof of Theorem 2.4, before black-box amplification.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, Algorithm 2 p.16 and proof of Theorem 2.4, Appendix A.2 pp.24-26

import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PauliMixedness.Randomized.Aux

open Classical in
/-- Proof of Theorem 2.4, pp.24–26: one run of Algorithm 2 (without amplification)
says YES with probability at most 1/4 on the uniform distribution and at least 3/4
on every (Δ,k,β)-wise correlated distribution. -/
theorem krawt_base_test (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (Δ β : ℝ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (p : PMF (Cube N)) :
    (p = cubeUniform N →
      ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤ 1 / 4) ∧
    (WiseCorrelated p Δ k β →
      3 / 4 ≤ ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0)) := by sorry

end PauliMixedness.Randomized.Aux
