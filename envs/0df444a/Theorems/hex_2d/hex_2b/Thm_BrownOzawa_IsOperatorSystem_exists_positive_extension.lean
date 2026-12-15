-- Prove2me | Theorems.hex_2d.hex_2b.Thm_BrownOzawa_IsOperatorSystem_exists_positive_extension
-- name    : BrownOzawa.IsOperatorSystem.exists_positive_extension
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:55:10.957972+00:00
-- url     : https://prove2.me/theorems/2d2b6439-2eaa-5f13-95fd-73bcfbeb2681
-- title:
--   Krein's extension theorem for positive functionals on operator systems
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $E\subseteq A$ an operator system and $\psi\colon E\to\mathbb C$ a positive linear functional ($\psi(x)\ge0$ whenever $x\in E$ is positive in $A$). Then there is a bounded linear functional $g\colon A\to\mathbb C$ with
--   $$g|_E=\psi\qquad\text{and}\qquad g(a)\ge0\ \text{for every positive }a\in A.$$
--
--   **Formalization Note** $\psi$ is only assumed linear; boundedness follows from positivity.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Lemma 1.5.15 and the proof of Corollary 1.5.16, pp. 16-17. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

theorem BrownOzawa.IsOperatorSystem.exists_positive_extension (ψ : E →ₗ[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    ∃ g : A →L[ℂ] ℂ, (∀ x : E, g x = ψ x) ∧ ∀ a : A, 0 ≤ a → 0 ≤ g a := by sorry
