-- Prove2me | Theorems.hex_36.hex_05.Thm_BrownOzawa_exists_cp_iff_hat_nonneg
-- name    : BrownOzawa.exists_cp_iff_hat_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:03:33.3812+00:00
-- url     : https://prove2.me/theorems/360501a1-26cc-5d20-95e8-c4fdae3b6211
-- title:
--   Proposition 1.5.14 — $\varphi\colon A\to M_n(\mathbb C)$ is c.p. iff $\widehat\varphi$ is positive on $M_n(A)$
-- statement:
--   Let $A$ be a C$^*$-algebra, $n$ a finite index type and $\varphi\colon A\to M_n(\mathbb C)$ a linear map, and define the functional $\widehat\varphi$ on $M_n(A)$ by
--   $$\widehat\varphi\big([a_{ij}]\big)=\sum_{i,j=1}^n\varphi(a_{ij})_{ij}.$$
--   Then $\varphi$ is completely positive if and only if $\widehat\varphi$ is positive, that is $\widehat\varphi(a)\ge0$ for every positive $a\in M_n(A)$.
--
--   This gives the bijection $\mathrm{CP}(A,M_n(\mathbb C))\cong M_n(A)^*_+$ of the book, the counterpart of Choi's theorem (Proposition 1.5.12) for maps into matrix algebras.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. “$\varphi$ is completely positive” is the existence of a `CompletelyPositiveMap` with underlying linear map $\varphi$. The book assumes $A$ unital; here $A$ may be non-unital. The proof is algebraic and does not use the GNS representation of $\widehat\varphi$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.14, p. 16. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

section
open BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa.exists_cp_iff_hat_nonneg (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∃ ψ : A →CP CStarMatrix n n ℂ, ψ.toLinearMap = φ) ↔
      ∀ a : CStarMatrix n n A, 0 ≤ a → 0 ≤ hat φ a := by sorry
