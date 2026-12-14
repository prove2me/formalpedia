-- Prove2me | Theorems.hex_0f.hex_ce.Thm_BrownOzawa_stinespring
-- name    : BrownOzawa.stinespring
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:59:52.612869+00:00
-- url     : https://prove2.me/theorems/0fce62b5-44cd-576a-b6f5-7c0aec188f8d
-- title:
--   Theorem 1.5.3 (Stinespring's dilation theorem) — $\varphi(a)=V^*\pi(a)V$ with a minimal dilation
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map. Then there exist a Hilbert space $\widehat H$, a unital $*$-representation $\pi\colon A\to\mathbb B(\widehat H)$ and a bounded operator $V\colon H\to\widehat H$ such that
--   $$\varphi(a)=V^*\pi(a)V\quad\text{for every }a\in A,\qquad \|V\|^2=\|\varphi(1)\|,$$
--   and the dilation is minimal: the linear span of $\{\pi(a)V\xi : a\in A,\ \xi\in H\}$ is dense in $\widehat H$.
--
--   This is Stinespring's dilation theorem, the generalization of the GNS construction to completely positive maps. It is the basic structure theorem for completely positive maps and is used for the Schwarz inequality and multiplicative domains (Proposition 1.5.7).
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. The Hilbert space $\widehat H$ is quantified as a type in the universe of $A$ and $H$, with its normed group, inner product and completeness structures.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Theorem 1.5.3, p. 10, with the minimality of Remark 1.5.5, p. 11. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

section
open BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (φ : A →CP (H →L[ℂ] H))

section
open BrownOzawa.PreStinespring

variable {φ}

end

section
open BrownOzawa.PreStinespring

variable {φ}

end

open PreStinespring

theorem BrownOzawa.stinespring :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ a, φ a = adjoint V ∘L π a ∘L V) ∧ ‖V‖ ^ 2 = ‖φ 1‖ ∧
      Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K) := by sorry
