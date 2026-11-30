-- Prove2me | Theorems.hex_25.hex_2d.Thm_RGGThreshold_rbt_f0
-- name    : RGGThreshold.rbt_f0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:29.112351+00:00
-- url     : https://prove2.me/theorems/252d489c-7929-5ba0-8405-e03811e60688
-- title:
--   Structure of $M$ and $\kappa$ in the final calculation of Lemma 7.4
-- statement:
--   For every $K,C_1>0$ and $B_1$ there are $C>0$ and $B,N$ such that for $n\ge N$, parameters in $\mathrm{RbtRange}(C,B)$ and data satisfying $\mathrm{RbtHyp}$:
--
--   1. $\kappa_{ij}\ge 0$ for all $i,j$;
--   2. every row of $M$ has absolute sum
--   $$\sum_j |M_{ij}|\le C L^B\,\sqrt d\,n\,\big(p+\sqrt{n/d}\big);$$
--   3. every entry of $Mm$ satisfies
--   $$\Big|\sum_j M_{ij}m_j\Big|\le C L^B(\log d)^B\Big(p\sqrt n+\frac{n\sqrt n}{\sqrt d}\Big).$$
--
--   These are the Schur-test replacements for the operator-norm bound of Claim 8.5 and for $\|a\|_\infty$; they feed the MGF bound for the quadratic form $X=u^\top Mu$.
--
--   **Setting.** Here $L=\log n$, $\lambda_{ij}$ are the weights of $H$ ($\lambda_{ij}=a/p$ on edges, $-a/(1-p)$ on non-edges, $a=\phi(z_p)$), $\iota_{ij}=\langle \pi_v(w_i),\pi_v(w_j)\rangle$ are the inner products of the first $v$ coordinates of the rows of $W$, and
--   $$M_{ij}=\tfrac{\sqrt d}{2}\big(\lambda_{vij}+q_{vij}\big),\qquad \kappa_{ij}=\tfrac d2\,\lambda(\alpha_{vij})\big(\lambda(\alpha_{vij})+\alpha_{vij}\big)\qquad(v<i<j),$$
--   symmetrised for $M$ and zero otherwise, as in Section 8 with $\lambda_{vij}=\pm\lambda(\alpha_{vij})$ and $q_{vij}$ the correction of Claim 7.3. The hypothesis $\mathrm{RbtHyp}$ states that $H\in\mathcal E_w$ (constant $K$), $v+1<n$, the projection event $\Pi_v$ holds, and $m,e,f$ approximate the first, second and fourth moments of the revealed coordinates as in Proposition 6.1 (errors $C_1L^{B_1}(\log d)^{B_1}n/d^{3/2}$, $C_1L^{B_1}(\log d)^{B_1}\sqrt n/d^{3/2}$ and $0\le f_i\le C_1L^{B_1}/d^2$). $\mathrm{RbtRange}(C,B)$ is the range $n^{-1/5}L^B\le p\le 1/3$, $d\ge Cn^2pL^B$, $d\ge n^{12/5}$, $d\ge n^3p^3$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Section 8.2–8.3, Claim 8.5 (p.29) and the bound on $\|a\|_\infty$ (p.30), spectral-free form

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbt_f0 : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    (∀ i j, 0 ≤ rbtKap p d H v W i j) ∧
    (∀ i, ∑ j, |rbtM p d H v W i j| ≤ C * Real.log n ^ B * rbtR0 n p d) ∧
    (∀ i, |∑ j, rbtM p d H v W i j * m j| ≤
      C * Real.log n ^ B * Real.log d ^ B * rbtA0 n p d) := by sorry

end RGGThreshold
