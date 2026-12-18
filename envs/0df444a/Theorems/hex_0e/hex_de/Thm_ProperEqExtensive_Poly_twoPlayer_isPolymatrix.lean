-- Prove2me | Theorems.hex_0e.hex_de.Thm_ProperEqExtensive_Poly_twoPlayer_isPolymatrix
-- name    : ProperEqExtensive.Poly.twoPlayer_isPolymatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:29:10.754951+00:00
-- url     : https://prove2.me/theorems/0ede103c-2b58-54e3-ae1d-0f226b1268d4
-- title:
--   Two-player extensive-form games are polymatrix
-- statement:
--   Every two-player extensive-form game is polymatrix.
--
--   Let $\Gamma$ be an extensive-form game in sequence form with players $\{1,2\}$, sequence-form strategy polytopes $X_1, X_2$ and utilities
--
--   $$u_i(x_1,x_2)=\sum_{z} \mathrm{pay}_i(z)\, x_1[\sigma_1(z)]\, x_2[\sigma_2(z)],$$
--
--   where the sum ranges over the leaves $z$ and $\sigma_j(z)$ is player $j$'s last sequence before $z$. Then each $u_i$ is bilinear: there are matrices $A_{ij}$ ($j\ne i$) with
--
--   $$u_i(x_i, x_{-i}) = x_i^{\top} A_{ij}\, x_j \qquad \text{for all } x \in X_1\times X_2 .$$
--
--   This is the remark on p. 14 of the source that two-player games are polymatrix. It means that Theorem 5.7 (2) (PPAD membership of exact proper equilibria in polymatrix games) applies to every two-player extensive-form game.
--
--   **Formalization Note** The identity is proved for all real profiles, not just those in the strategy polytopes.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), p. 14 (PDF p. 16), remark after Lemma 5.4: 'Two-player games are obviously polymatrix'.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Poly

open ProperEqExtensive

theorem twoPlayer_isPolymatrix (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix := by sorry

end ProperEqExtensive.Poly
