-- Prove2me | Theorems.hex_3e.hex_58.Thm_FullHolant_Supplement_lemma_F_6_18_zero_endpoint_pairs
-- name    : FullHolant.Supplement.lemma_F_6_18_zero_endpoint_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:24.089302+00:00
-- url     : https://prove2.me/theorems/3e5811f5-c5e9-5f65-b91b-3d63881ad481
-- title:
--   Proposition F.6.18 (zero endpoints) — at most two central pairs, with coefficients $\rho(1,\delta,-\gamma,-\delta\gamma^{-1})$
-- statement:
--   This is the zero-endpoint case, in even Walsh parity, of the proof of Proposition F.6.18 (Dihedral quaternary classification).
--
--   Let $N\ge3$ be odd and write $\mu_N$ for the $N$-th roots of unity. Let $\tilde q$ be an even-parity quaternary Walsh tensor with $p=\tilde q_{0000}=0$ and $t=\tilde q_{1111}=0$, and write $x_{ab}=\tilde q(\mathbf 1_{\{a,b\}})$ as in Equation (F.21). Assume:
--
--   1. **Phase contractions (Lemma F.6.15, case 2).** Each central complementary pair
--   $$B_{01}=(x_{01},x_{23}),\qquad B_{02}=(x_{02},x_{13}),\qquad B_{03}=(x_{03},x_{12})$$
--   is either zero or of the form $\rho_I(1,\alpha_I)$ with $\rho_I\ne0$ and $\alpha_I\in\mu_N$.
--   2. **Reflection contractions.** The relations $R_N(x_{jk},x_{ik},x_{jl},x_{il})$ hold for the orderings $(i,j,k,l)=(2,1,0,3)$, $(3,1,0,2)$ and $(3,2,0,1)$, that is,
--   $$R_N(x_{01},x_{02},x_{13},x_{23}),\qquad R_N(x_{01},x_{03},x_{12},x_{23}),\qquad R_N(x_{02},x_{03},x_{12},x_{13}).$$
--   Here $R_N(a,b,c,d)$ means that, for some $\alpha\in\mu_N$, either $c=-\alpha a$ and $d=-\alpha b$, or $b=c=0$ and $d=\alpha a$, or $a=d=0$ and $c=\alpha b$.
--
--   Then:
--
--   1. the three central pairs are not all nonzero;
--   2. if $B_{01}$ and $B_{02}$ are both nonzero, then, with $x=\mathbf 1_{\{0,1\}}$ and $y=\mathbf 1_{\{1,3\}}$, there are $\rho\ne0$ and $\delta,\gamma\in\mu_N$ such that
--   $$(\tilde q_x,\tilde q_{\bar x},\tilde q_y,\tilde q_{\bar y})=(x_{01},x_{23},x_{13},x_{02})=\rho\,(1,\delta,-\gamma,-\delta\gamma^{-1}),$$
--   which is Equation (F.24).
--
--   In the proof of Proposition F.6.18, three nonzero central pairs would require three pairwise ratios in $-\mu_N$, although the product of two of them lies in $\mu_N$. This leaves at most two complementary pairs, carrying the coefficients of Equation (F.24).
--
--   **Formalization Note.** The six central coefficients are separate complex variables, and $\mu_N$-membership is written as $\alpha^N=1$. Only the three reflection relations that are needed are assumed. The two-pair conclusion is stated for $B_{01},B_{02}$; the other choices of two pairs are symmetric.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.18 ('With zero endpoints, three nonzero central coefficient pairs would require three pairwise ratios in -mu_N, although the product of two lies in mu_N. Thus at most two complementary pairs have nonzero coefficients.'), Equation (F.24), p.F-42 (PDF p.60); Lemma F.6.15 case 2, p.F-39.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_zero_endpoint_pairs (N : ℕ) (hN : Odd N) (x01 x02 x03 x12 x13 x23 : ℂ)
    (hB1 : (x01 = 0 ∧ x23 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x01 = ρ ∧ x23 = ρ * α)
    (hB2 : (x02 = 0 ∧ x13 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x02 = ρ ∧ x13 = ρ * α)
    (hB3 : (x03 = 0 ∧ x12 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x03 = ρ ∧ x12 = ρ * α)
    (hR12 : ∃ α : ℂ, α ^ N = 1 ∧ ((x13 = -α * x01 ∧ x23 = -α * x02) ∨
      (x02 = 0 ∧ x13 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x13 = α * x02)))
    (hR13 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x01 ∧ x23 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x12 = α * x03)))
    (hR23 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x02 ∧ x13 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x13 = α * x02) ∨ (x02 = 0 ∧ x13 = 0 ∧ x12 = α * x03))) :
    ¬ (x01 ≠ 0 ∧ x02 ≠ 0 ∧ x03 ≠ 0) ∧
    (x01 ≠ 0 → x02 ≠ 0 → ∃ ρ δ γ : ℂ, ρ ≠ 0 ∧ δ ^ N = 1 ∧ γ ^ N = 1 ∧
      x01 = ρ ∧ x23 = ρ * δ ∧ x13 = ρ * (-γ) ∧ x02 = ρ * (-(δ * γ⁻¹))) := by sorry

end FullHolant.Supplement
