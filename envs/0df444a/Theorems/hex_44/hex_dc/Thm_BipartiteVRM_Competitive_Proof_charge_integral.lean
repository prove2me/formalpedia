-- Prove2me | Theorems.hex_44.hex_dc.Thm_BipartiteVRM_Competitive_Proof_charge_integral
-- name    : BipartiteVRM.Competitive.Proof.charge_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:07.003502+00:00
-- url     : https://prove2.me/theorems/44dcf80c-277c-5988-975e-85cc20db34f5
-- title:
--   Integral of the Case 2 charge-rate envelope
-- statement:
--   Let $b\in\mathbb R$, $L\ge0$, $c\ge0$, and let $m\ge1$ be an integer. Then
--
--   $$\int_{-\infty}^{\infty}g(t)\,dt\le\frac{L}{m}+c\ln m,\qquad g(t)=\begin{cases}\min\{1,\,c/(t-b)\}& b<t\le b+L,\\ 0&\text{otherwise,}\end{cases}$$
--
--   the integral being the extended nonnegative Lebesgue integral. Splitting at $b+L/m$ and bounding the minimum by $1$ before and by $c/(t-b)$ after gives the bound. With $L=(\gamma+1)\mathrm{OPT}$ and $c=(\gamma+1)D(e)$ this is the estimate (4.7) behind Lemma 4.5.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §4.4 (p. 12), computation (4.7)

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem charge_integral (b L c : ℝ) (m : ℕ) (hL : 0 ≤ L) (hc : 0 ≤ c) (hm : 1 ≤ m) :
    ∫⁻ t, ENNReal.ofReal (if b < t ∧ t ≤ b + L then min 1 (c / (t - b)) else 0) ≤
      ENNReal.ofReal (L / m + c * Real.log m) := by sorry

end BipartiteVRM.Competitive.Proof
