-- Prove2me | Theorems.hex_1a.hex_b2.Thm_CalibMechDesign_prefixContinuationTest
-- name    : CalibMechDesign.prefixContinuationTest
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:47.817864+00:00
-- url     : https://prove2.me/theorems/1ab28edf-ef6c-5d0d-be8e-93bfad9bba14
-- title:
--   Payoff tests on a prefix and its continuation
-- statement:
--   Fix a finite public history $h$ of length $k$ and a payoff $g$. The difference between the expected average payoff marked by the event $h$ and the average of the marked one-period payoffs from dates $i\ge k$ tends to zero:
--   $$\lim_{T\to\infty}\left[\sum_{s,t,a}X_h^T(s,t,a)g(a,t,s)-\frac1T\sum_{i=k}^{T-1}E[1_h g(a_i,t_i,s)]\right]=0.$$
--   Each one-period expectation can be evaluated at horizon $i+1$. This permits deviations that start after the specified history.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, proof of the necessity direction of Theorem 4, prefix-dependent continuation deviations (C.30)–(C.32), pp. 52–53.

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical Filter Topology

theorem CalibMechDesign.prefixContinuationTest {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hp : ∀ k n (e : k ≤ n) s (h : Word Θ A k), ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (k) (h : Word Θ A k) (g : A → Θ → Ω → ℝ) :
    let late (i : ℕ) := if k ≤ i then ∑ s, ∑ y : Word Θ A (i+1),
      (if Hit h y then P (i+1) s y * g (y (Fin.last i)).2 (y (Fin.last i)).1 s else 0) else 0
    Tendsto (fun T => test P h T g - (1/(T:ℝ))*∑ i : Fin T, late i.val) atTop (𝓝 0) := by sorry
