-- Prove2me | Theorems.hex_3b.hex_30.Thm_RGGThreshold_rbg_f3est
-- name    : RGGThreshold.rbg_f3est
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:19:05.773961+00:00
-- url     : https://prove2.me/theorems/3b308215-f058-5940-9862-0c8061ac1d96
-- title:
--   Explicit bounds on the quadratic-form error quantities in Lemma 7.4
-- statement:
--   Let $K,C_1\ge 0$, $n,d\ge 3$, $0<p\le 1/3$ with $np\ge 1$ and $p\sqrt n\ge 1$, write $L=\log n$, $Q=L+3$, $c_1=C_1(8^{B_1}+(4B_1)^{B_1})$, and assume the explicit lower bounds
--   $$d\ge 6400L^3n^2,\ d\ge 518400L^2n^2p,\ d\ge 12c_1L^{2B_1}n^2,\ d\ge 144c_1^2L^{4B_1}n^2,\ d\ge 4c_1^2L^{4B_1}n^2,\ d\ge 72000^2\cdot 65536(K+2)^2L^9n^2,$$
--   and $n\ge 2c_1L^{2B_1}$. If the data $(H,v,W,m,e,f)$ satisfy $\mathrm{RbtHyp}(K,C_1,B_1)$ then, with $M,\kappa$ as in Section 8, $b=10\sqrt{\log d/d}$ and $Y=n^2p/d$:
--   $$4\cdot\tfrac12\mathrm{Var}(X)\le 836Q^6(K+2)^2L\,Y,\qquad 0\le \delta_2\le 20400Q^4(K+2)^2L(\log d)^2\,Y,$$
--   $$\sqrt{V_Y}\le 10Q^4(K+1)(1+C_1L^{B_1})\,\frac{n^{3/2}p^{1/2}}{d},\qquad 0\le b^4\sum_{i,j}\kappa_{ij}\le 30000Q^2(K+1)(\log d)^2\,Y.$$
--   Here $\tfrac12\mathrm{Var}(X)$, $\delta_2=b^4\sum M_{ij}^2+b^2\sum_i(\sum_jM_{ij}m_j)^2$ and $V_Y$ are the quantities qfHalfVar, qfDelta2 and qfVarY of the definitions file. These are the explicit estimates used to verify the three conditions of rbt_f3.
--
--   **Setting.** $\lambda_{ij}$ are the weights of $H$, $M_{ij}=\tfrac{\sqrt d}{2}(\lambda_{vij}+q_{vij})$ and $\kappa_{ij}=\tfrac d2\lambda(\alpha_{vij})(\lambda(\alpha_{vij})+\alpha_{vij})$ for $v<i,j$, $i\neq j$ (zero otherwise); RbtHyp states $H\in\mathcal E_w$ (constant $K$), $v+1<n$, the projection event, and the moment approximations of Proposition 6.1.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Proof of Lemma 7.4 and Claim 8.8, pp.32–33 (explicit-constant form of the estimates feeding rbt_f3)

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbg_f3est (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (hn : 3 ≤ n) (hd : 3 ≤ d) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p)
    (hpsn : 1 ≤ p * Real.sqrt n)
    (H1 : 6400 * Real.log n ^ 3 * (n : ℝ) ^ 2 ≤ d)
    (H2 : 518400 * Real.log n ^ 2 * ((n : ℝ) ^ 2 * p) ≤ d)
    (H3 : 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H4 : 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H5 : 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H6 : 72000 ^ 2 * 65536 * (K + 2) ^ 2 * Real.log n ^ 9 * (n : ℝ) ^ 2 ≤ d)
    (HN : 2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) ≤ n)
    (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    4 * qfHalfVar (rbtM p d H v W) m e ≤
      836 * (Real.log n + 3) ^ 6 * (K + 2) ^ 2 * Real.log n * ((n : ℝ) ^ 2 * p / d) ∧
    0 ≤ qfDelta2 (rbtM p d H v W) m (rbtB d) ∧
    qfDelta2 (rbtM p d H v W) m (rbtB d) ≤
      20400 * (Real.log n + 3) ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) ∧
    Real.sqrt (qfVarY (rbtKap p d H v W) e f) ≤
      10 * (Real.log n + 3) ^ 4 * (K + 1) * (1 + C₁ * Real.log n ^ B₁) *
        (n * Real.sqrt n * Real.sqrt p / d) ∧
    0 ≤ rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ∧
    rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ≤
      30000 * (Real.log n + 3) ^ 2 * (K + 1) * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) := by sorry

end RGGThreshold
