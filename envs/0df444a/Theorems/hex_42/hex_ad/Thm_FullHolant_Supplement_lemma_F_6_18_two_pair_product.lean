-- Prove2me | Theorems.hex_42.hex_ad.Thm_FullHolant_Supplement_lemma_F_6_18_two_pair_product
-- name    : FullHolant.Supplement.lemma_F_6_18_two_pair_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:05.138597+00:00
-- url     : https://prove2.me/theorems/42ad6967-695f-5254-a2d5-029b0a729dcc
-- title:
--   Proposition F.6.18 (proof) — two complementary pairs with $\tilde q_x\tilde q_{\bar x}=\tilde q_y\tilde q_{\bar y}$ form a product of two nonsingular binaries
-- statement:
--   This is the final step of the proof of Proposition F.6.18 (Dihedral quaternary classification), for the case of two nonzero complementary pairs.
--
--   Let $T$ be a quaternary tensor on $\{0,1\}^4$. The following are equivalent.
--   1. $T$ is a product of two nonsingular diagonal binaries on the variable pairs $\{1,2\}$ and $\{3,4\}$:
--   $$T(x_1,x_2,x_3,x_4)=\begin{pmatrix}p_0&0\\0&p_1\end{pmatrix}_{x_1x_2}\begin{pmatrix}r_0&0\\0&r_1\end{pmatrix}_{x_3x_4},\qquad p_0p_1r_0r_1\ne0.$$
--   2. The support of $T$ is exactly the two complementary pairs $\{0000,1111\}$ and $\{1100,0011\}$, and
--   $$T_{0000}\,T_{1111}=T_{1100}\,T_{0011}.$$
--
--   In Proposition F.6.18, Equation (F.24) gives coefficients $\rho(1,\delta,-\gamma,-\delta\gamma^{-1})$ on two complementary pairs $\{x,\bar x\},\{y,\bar y\}$, so that $\tilde q_x\tilde q_{\bar x}=\tilde q_y\tilde q_{\bar y}$. Up to flips and a permutation of variables the support is $\{0000,1111,1100,0011\}$. By the equivalence above, the Walsh tensor is then a product of two nonsingular weighted equality binaries, which places it in the class $\mathcal P$ as required by Equation (F.15). Disequality factors arise from the flips.
--
--   **Formalization Note.** Strings are `Fin 4 → Bool` with variables $x_1,\dots,x_4$ indexed $0,\dots,3$. The support condition is that $T(x)\ne0$ implies $x_1=x_2$ and $x_3=x_4$, together with nonvanishing at the four strings.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.18, last paragraph ('Up to flips and permutation, a support consisting of two complementary pairs is {0000,1111,1100,0011}, and Equation (F.24) gives q_x q_xbar = q_y q_ybar ... Hence it is a product of two nonsingular weighted equality/disequality binaries.'), p.F-42 (PDF p.60).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_two_pair_product (T : (Fin 4 → Bool) → ℂ) :
    (∃ p₀ p₁ r₀ r₁ : ℂ, p₀ ≠ 0 ∧ p₁ ≠ 0 ∧ r₀ ≠ 0 ∧ r₁ ≠ 0 ∧ ∀ x : Fin 4 → Bool,
      T x = (if x 0 = x 1 then (if x 0 then p₁ else p₀) else 0) *
        (if x 2 = x 3 then (if x 2 then r₁ else r₀) else 0)) ↔
    ((∀ x : Fin 4 → Bool, T x ≠ 0 → x 0 = x 1 ∧ x 2 = x 3) ∧
      T ![false, false, false, false] ≠ 0 ∧ T ![true, true, true, true] ≠ 0 ∧
      T ![true, true, false, false] ≠ 0 ∧ T ![false, false, true, true] ≠ 0 ∧
      T ![false, false, false, false] * T ![true, true, true, true] =
        T ![true, true, false, false] * T ![false, false, true, true]) := by sorry

end FullHolant.Supplement
