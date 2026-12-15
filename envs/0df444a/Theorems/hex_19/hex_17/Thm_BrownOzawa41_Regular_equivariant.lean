-- Prove2me | Theorems.hex_19.hex_17.Thm_BrownOzawa41_Regular_equivariant
-- name    : BrownOzawa41.Regular.equivariant
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:19.210847+00:00
-- url     : https://prove2.me/theorems/1917465f-17ce-5b6a-892d-dd50fae3361d
-- title:
--   The canonical expectation is G-equivariant
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms commuting with scalars and with the star (`StarAction`), and let $\rho : A \to B(H)$ be a unital \*-representation on a Hilbert space $H$. On $K = \ell^2(G, H)$, let $\tilde\rho(a)$ act by $(\tilde\rho(a)\xi)(i) = \rho(i^{-1} \cdot a)\,\xi(i)$ and $\lambda_g$ by $(\lambda_g \xi)(i) = \xi(g^{-1} i)$. The reduced crossed product `Cross ρ G` is the norm closure of the image of the skew group ring $A[G]$ under $\sum_g a_g u_g \mapsto \sum_g \tilde\rho(a_g)\lambda_g$ (`embed`), a C\*-subalgebra of $B(K)$. Assume $\rho$ is injective (faithful). Then `fourier ρ hρ g : Cross ρ G → A` is the continuous linear map with $\rho(\mathrm{fourier}_g(T)) = $ the $(1, g^{-1})$ block of $T$, so that $\mathrm{fourier}_g(\mathrm{embed}(x))$ is the $g$-th coefficient of $x$, and the expectation $E = \mathrm{fourier}_1$ (`expectation`). $u_g$ (`unitaryAt`) is the image of $1 \cdot u_g$. For $x \in A \rtimes_r G$ and $g \in G$: $E(u_g x u_g^*) = g \cdot E(x)$.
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

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

theorem BrownOzawa41.Regular.equivariant (x : Cross ρ G) (g : G) :
    expectation (G := G) ρ hρ (unitaryAt ρ g * x * star (unitaryAt ρ g)) =
    g • expectation (G := G) ρ hρ x := by sorry
