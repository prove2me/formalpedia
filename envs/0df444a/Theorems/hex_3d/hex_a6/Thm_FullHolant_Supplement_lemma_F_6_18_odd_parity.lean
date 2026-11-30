-- Prove2me | Theorems.hex_3d.hex_a6.Thm_FullHolant_Supplement_lemma_F_6_18_odd_parity
-- name    : FullHolant.Supplement.lemma_F_6_18_odd_parity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:21.673775+00:00
-- url     : https://prove2.me/theorems/3da6d800-f195-5a6a-81c6-b3b855c36a5c
-- title:
--   Proposition F.6.18 (odd parity) — at most two nonzero complementary pairs, with $\mu_N$ and $-\mu_N$ ratios
-- statement:
--   This is the odd-parity half of the proof of Proposition F.6.18 (Dihedral quaternary classification).
--
--   Let $N\ge3$ be odd and write $\mu_N$ for the $N$-th roots of unity. Let $\tilde q$ be a quaternary Walsh tensor supported on strings of odd Hamming weight, and put
--   $$u_a=\tilde q(e_a),\qquad v_a=\tilde q(\mathbf 1_4\oplus e_a),\qquad a\in[4].$$
--   The support is then organized into the four complementary pairs $(u_a,v_a)$. For $a,b,c,d\in\mathbb C$, let $R_N(a,b,c,d)$ mean that, for some $\alpha\in\mu_N$, one of the systems (F.18)–(F.20) holds:
--   $$c=-\alpha a,\ d=-\alpha b;\qquad b=c=0,\ d=\alpha a;\qquad a=d=0,\ c=\alpha b .$$
--   Assume that, for every ordering $(i,j,k,l)$ of $[4]$, the phase and reflection contraction conditions give
--   $$R_N(u_k,v_l,u_l,v_k)\qquad\text{and}\qquad R_N(u_j,u_i,v_i,v_j).$$
--   Then:
--
--   1. every complementary pair is either zero or has both entries nonzero: $u_a=0\iff v_a=0$;
--   2. at most two complementary pairs are nonzero;
--   3. on every nonzero pair, $v_k=\delta u_k$ for some $\delta\in\mu_N$;
--   4. if two different pairs $k\ne l$ are nonzero, then for some $\gamma\in\mu_N$,
--   $$u_l=-\gamma\,u_k,\qquad v_k=-\gamma\,v_l .$$
--
--   With $\rho=u_k$ and the orientation $x=e_k$, items 3 and 4 give the coefficient forms $\rho(1,\delta)$ of Equation (F.23) and $\rho(1,\delta,-\gamma,-\delta\gamma^{-1})$ of Equation (F.24). This is the statement "applying the same argument to both orientations of the reflection kernels gives the identical conclusion on the odd Hamming-weight positions" in the proof of Proposition F.6.18.
--
--   **Formalization Note.** The coordinates are functions `u v : Fin 4 → ℂ`, and $\mu_N$-membership is written as $\alpha^N=1$. The phase relation is assumed for every ordered pair $k\ne l$ of residual variables, and the reflection relation for every ordered pair $i\ne j$ of contracted variables. Together these cover all orderings $(i,j,k,l)$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Section F.6.5.2: odd-parity coordinates u_i = q(e_i), v_i = q(1_4 + e_i) and the relations R_N(u_k,v_l,u_l,v_k), R_N(u_j,u_i,v_i,v_j), p.F-41 (PDF p.59); proof of Proposition F.6.18 ('Phase contractions give a mu_N-ratio on every nonzero complementary pair ... at most two complementary pairs have nonzero coefficients. Applying the same argument to both orientations of the reflection kernels gives the identical conclusion on the odd Hamming-weight positions.'), Equations (F.23)-(F.24), p.F-42 (PDF p.60).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_odd_parity (N : ℕ) (hN : Odd N) (u v : Fin 4 → ℂ)
    (hP : ∀ k l : Fin 4, k ≠ l → ∃ α : ℂ, α ^ N = 1 ∧
      ((u l = -α * u k ∧ v k = -α * v l) ∨ (v l = 0 ∧ u l = 0 ∧ v k = α * u k) ∨
        (u k = 0 ∧ v k = 0 ∧ u l = α * v l)))
    (hR : ∀ i j : Fin 4, i ≠ j → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i))) :
    (∀ a, u a = 0 ↔ v a = 0) ∧
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ¬ (u a ≠ 0 ∧ u b ≠ 0 ∧ u c ≠ 0)) ∧
    (∀ k, u k ≠ 0 → ∃ δ : ℂ, δ ^ N = 1 ∧ v k = δ * u k) ∧
    (∀ k l, k ≠ l → u k ≠ 0 → u l ≠ 0 →
      ∃ γ : ℂ, γ ^ N = 1 ∧ u l = -γ * u k ∧ v k = -γ * v l) := by sorry

end FullHolant.Supplement
