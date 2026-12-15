-- Prove2me | Theorems.hex_31.hex_08.Thm_BrownOzawa41_Regular_proposition419
-- name    : BrownOzawa41.Regular.proposition419
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:21.221604+00:00
-- url     : https://prove2.me/theorems/31088ec3-37a0-53e3-bccf-9aec47b29a54
-- title:
--   Proposition 4.1.9: the canonical expectation on the reduced crossed product
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms commuting with scalars and with the star (`StarAction`), and let $\rho : A \to B(H)$ be a unital \*-representation on a Hilbert space $H$. On $K = \ell^2(G, H)$, let $\tilde\rho(a)$ act by $(\tilde\rho(a)\xi)(i) = \rho(i^{-1} \cdot a)\,\xi(i)$ and $\lambda_g$ by $(\lambda_g \xi)(i) = \xi(g^{-1} i)$. The reduced crossed product `Cross ρ G` is the norm closure of the image of the skew group ring $A[G]$ under $\sum_g a_g u_g \mapsto \sum_g \tilde\rho(a_g)\lambda_g$ (`embed`), a C\*-subalgebra of $B(K)$. Assume $\rho$ is injective. Give `Cross ρ G` its C\*-algebra order. Then there is exactly one completely positive map $E : A \rtimes_r G \to A$ with $E(\mathrm{embed}(x)) = x_1$ (the coefficient at the identity) for every $x \in A[G]$, and this $E$ satisfies: $E(1) = 1$; $E(a) = a$ for $a \in A$ (via the inclusion `incl`); $E(a x b) = a E(x) b$ for $a, b \in A$; $\|E(x)\| \le \|x\|$; $E(x^* x) = 0 \iff x = 0$ (faithful); and $E(u_g x u_g^*) = g \cdot E(x)$ (equivariant).
--
--   _Role:_ Proposition 4.1.9.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9 (the canonical conditional expectation on a reduced crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 4.1.9

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

attribute [local instance] BrownOzawa41.Regular.crossOrder BrownOzawa41.Regular.crossStarOrder

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
variable [PartialOrder A] [StarOrderedRing A]
set_option maxHeartbeats 1500000
include hρ

theorem BrownOzawa41.Regular.proposition419 :
    ∃! E : Cross ρ G →CP A,
      (∀ x : SkewMonoidAlgebra A G, E (embed ρ x) = x.coeff 1) ∧
      E 1 = 1 ∧
      (∀ a, E (incl (G := G) ρ a) = a) ∧
      (∀ x a b, E (incl (G := G) ρ a * x * incl (G := G) ρ b) = a * E x * b) ∧
      (∀ x, ‖E x‖ ≤ ‖x‖) ∧
      (∀ x, E (star x * x) = 0 ↔ x = 0) ∧
      (∀ x g, E (unitaryAt ρ g * x * star (unitaryAt ρ g)) = g • E x) := by sorry
