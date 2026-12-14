-- Prove2me | Theorems.hex_38.hex_36.Thm_BrownOzawa_exists_cp_iff_choi_nonneg
-- name    : BrownOzawa.exists_cp_iff_choi_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:01:53.84512+00:00
-- url     : https://prove2.me/theorems/3836a6bb-e9af-5dbe-a063-f543eff2f844
-- title:
--   Proposition 1.5.12 (Choi) — $\varphi\colon M_n(\mathbb C)\to A$ is c.p. iff $[\varphi(e_{ij})]\ge0$
-- statement:
--   Let $A$ be a C$^*$-algebra, $n$ a finite index type and $\{e_{ij}\}$ the matrix units of $M_n(\mathbb C)$. A linear map $\varphi\colon M_n(\mathbb C)\to A$ is completely positive if and only if its Choi matrix is positive:
--   $$\varphi\ \text{completely positive}\iff [\varphi(e_{ij})]_{i,j}\ \ge 0\ \text{in } M_n(A).$$
--
--   Together with the inverse construction $a\mapsto\big(T\mapsto\sum_{i,j}T_{ij}a_{ij}\big)$, this gives the bijection $\mathrm{CP}(M_n(\mathbb C),A)\cong M_n(A)_+$ of the book. It is the standard way to check complete positivity of maps out of matrix algebras.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. “$\varphi$ is completely positive” is written as the existence of a `CompletelyPositiveMap` whose underlying linear map is $\varphi$. $A$ may be non-unital. The proof is algebraic and does not use a faithful representation of $A$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.12, p. 14. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

open scoped CStarAlgebra ComplexOrder

noncomputable section

section
open BrownOzawa

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem BrownOzawa.exists_cp_iff_choi_nonneg (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∃ ψ : CStarMatrix n n ℂ →CP A, ψ.toLinearMap = φ) ↔ 0 ≤ choi φ := by sorry
