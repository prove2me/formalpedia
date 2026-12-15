-- Prove2me | Theorems.hex_31.hex_d7.Thm_BrownOzawa_IsOperatorSystem_norm_eq_extension_nonneg
-- name    : BrownOzawa.IsOperatorSystem.norm_eq_extension_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:54:56.984883+00:00
-- url     : https://prove2.me/theorems/31d71ac9-0c13-5af5-aeff-3b898a125280
-- title:
--   Lemma 1.5.15 — norm-preserving extensions of positive functionals are positive
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $E\subseteq A$ an operator system and $\psi\colon E\to\mathbb C$ a bounded positive linear functional. If $g\colon A\to\mathbb C$ is a bounded linear functional extending $\psi$ with
--   $$\|g\|=\|\psi\|,$$
--   then $g$ is positive: $g(a)\ge0$ for every positive $a\in A$.
--
--   **Formalization Note** Positivity in $\mathbb C$ is `ComplexOrder`: $z\ge0$ means $z$ is real and nonnegative.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Lemma 1.5.15, p. 16. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
import Mathlib

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section
open BrownOzawa.IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

end
include hE

theorem BrownOzawa.IsOperatorSystem.norm_eq_extension_nonneg (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
    (g : A →L[ℂ] ℂ) (hg : ∀ x : E, g x = ψ x) (hn : ‖g‖ = ‖ψ‖) {a : A} (ha : 0 ≤ a) :
    0 ≤ g a := by sorry
