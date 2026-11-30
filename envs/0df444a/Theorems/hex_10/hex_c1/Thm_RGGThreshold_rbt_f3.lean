-- Prove2me | Theorems.hex_10.hex_c1.Thm_RGGThreshold_rbt_f3
-- name    : RGGThreshold.rbt_f3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:35.047959+00:00
-- url     : https://prove2.me/theorems/10c1f9b5-d84b-5b54-8187-af679c78ccc0
-- title:
--   Error terms in the final calculation of Lemma 7.4
-- statement:
--   For every $K,C_1,c_0>0$, $B_1$, and every $C',B'$ there are $C>0$ and $B,N$ such that for $n\ge N$, parameters in $\mathrm{RbtRange}(C,B)$, data satisfying $\mathrm{RbtHyp}$, and all $R,A\ge 0$ with
--   $$R\le C'L^{B'}\sqrt d\,n\big(p+\sqrt{n/d}\big),\qquad A\le C'L^{B'}(\log d)^{B'}\Big(p\sqrt n+\frac{n\sqrt n}{\sqrt d}\Big),$$
--   writing $b=10\sqrt{\log d/d}$, $\delta_1=b^2R+bA$ and $\delta_2=b^4\sum_{i,j}M_{ij}^2+b^2\sum_i(\sum_jM_{ij}m_j)^2$:
--
--   1. $\delta_1\le c_0$;
--   2. $4\cdot\tfrac12\operatorname{Var}(X)+C_1\delta_1\delta_2\le\log 4$, where $\tfrac12\operatorname{Var}(X)=2\sum_i\sigma_i^2(\sum_jM_{ij}m_j)^2+\sum_{i,j}M_{ij}^2\sigma_i^2\sigma_j^2$;
--   3. the error terms are of the order of $R_{n,d,p}$:
--   $$C_1\Big(\delta_1\delta_2+\sqrt{V_Y}+\Big(b^4\sum_{i,j}\kappa_{ij}\Big)^2\Big)\le CL^BR_{n,d,p},$$
--   where $V_Y=\sum_if_i(\sum_j(\kappa_{ij}+\kappa_{ji})e_j)^2+\sum_{i,j}(\kappa_{ij}+\kappa_{ji})^2f_if_j$ bounds $\operatorname{Var}Y'$.
--
--   These are the conditions under which the separation lemma and the quadratic-form MGF bound are applied in the proof of Lemma 7.4.
--
--   **Setting.** Here $L=\log n$, $\lambda_{ij}$ are the weights of $H$ ($\lambda_{ij}=a/p$ on edges, $-a/(1-p)$ on non-edges, $a=\phi(z_p)$), $\iota_{ij}=\langle \pi_v(w_i),\pi_v(w_j)\rangle$ are the inner products of the first $v$ coordinates of the rows of $W$, and
--   $$M_{ij}=\tfrac{\sqrt d}{2}\big(\lambda_{vij}+q_{vij}\big),\qquad \kappa_{ij}=\tfrac d2\,\lambda(\alpha_{vij})\big(\lambda(\alpha_{vij})+\alpha_{vij}\big)\qquad(v<i<j),$$
--   symmetrised for $M$ and zero otherwise, as in Section 8 with $\lambda_{vij}=\pm\lambda(\alpha_{vij})$ and $q_{vij}$ the correction of Claim 7.3. The hypothesis $\mathrm{RbtHyp}$ states that $H\in\mathcal E_w$ (constant $K$), $v+1<n$, the projection event $\Pi_v$ holds, and $m,e,f$ approximate the first, second and fourth moments of the revealed coordinates as in Proposition 6.1 (errors $C_1L^{B_1}(\log d)^{B_1}n/d^{3/2}$, $C_1L^{B_1}(\log d)^{B_1}\sqrt n/d^{3/2}$ and $0\le f_i\le C_1L^{B_1}/d^2$). $\mathrm{RbtRange}(C,B)$ is the range $n^{-1/5}L^B\le p\le 1/3$, $d\ge Cn^2pL^B$, $d\ge n^{12/5}$, $d\ge n^3p^3$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Proof of Lemma 7.4 and Claim 8.8, pp.32–33 (spectral-free form)

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbt_f3 : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ, ∀ c₀ : ℝ, 0 < c₀ →
    ∀ (C' : ℝ) (B' : ℕ),
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    ∀ R Aa : ℝ, 0 ≤ R → 0 ≤ Aa → R ≤ C' * Real.log n ^ B' * rbtR0 n p d →
    Aa ≤ C' * Real.log n ^ B' * Real.log d ^ B' * rbtA0 n p d →
    rbtB d ^ 2 * R + rbtB d * Aa ≤ c₀ ∧
    4 * qfHalfVar (rbtM p d H v W) m e +
        C₁ * (rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) ≤ Real.log 4 ∧
    C₁ * ((rbtB d ^ 2 * R + rbtB d * Aa) * qfDelta2 (rbtM p d H v W) m (rbtB d) +
        Real.sqrt (qfVarY (rbtKap p d H v W) e f) +
        (rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j) ^ 2) ≤
      C * Real.log n ^ B * Rerr n d p := by sorry

end RGGThreshold
