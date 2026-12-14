-- Prove2me | Theorems.hex_17.hex_a9.Thm_BrownOzawa_isCompletelyPositive_ofChoi_mul_star
-- name    : BrownOzawa.isCompletelyPositive_ofChoi_mul_star
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:02:23.048026+00:00
-- url     : https://prove2.me/theorems/17a98d3a-0900-5dc9-aab4-6a6b832b1f71
-- title:
--   Example 1.5.13 — the map $e_{ij}\mapsto a_ia_j^*$ is completely positive
-- statement:
--   Let $A$ be a C$^*$-algebra, $n$ a finite index type and $a_1,\dots,a_n\in A$. The linear map $\varphi\colon M_n(\mathbb C)\to A$ determined by
--   $$\varphi(e_{ij})=a_ia_j^*\qquad(1\le i,j\le n),$$
--   that is $\varphi(T)=\sum_{i,j}T_{ij}\,a_ia_j^*$, is completely positive.
--
--   This is the basic example of Proposition 1.5.12: the Choi matrix $[a_ia_j^*]$ factors as $XX^*$ with $X$ the matrix whose first column is $(a_1,\dots,a_n)^T$.
--
--   **Formalization Note** Complete positivity is `IsCompletelyPositive`: for every $k$ the inflation $\varphi_k$ maps positive elements of $M_k(M_n(\mathbb C))$ to positive elements of $M_k(A)$. $A$ may be non-unital.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Example 1.5.13, p. 15. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

open scoped CStarAlgebra ComplexOrder

noncomputable section

section
open BrownOzawa

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem BrownOzawa.isCompletelyPositive_ofChoi_mul_star (c : n → A) :
    IsCompletelyPositive (ofChoi (CStarMatrix.ofMatrix fun i j => c i * star (c j))) := by sorry
