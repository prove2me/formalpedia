-- Prove2me | Theorems.hex_39.hex_4b.Thm_BrownOzawa337_commuting
-- name    : BrownOzawa337.commuting
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:00.946977+00:00
-- url     : https://prove2.me/theorems/394b0a54-4cd8-5eaf-b955-ebc48e90caf4
-- title:
--   Commuting *-homomorphisms extend to the maximal tensor product
-- statement:
--   Let $A, B, C, D$ be (possibly non-unital) C\*-algebras in one universe, and let $j : A \odot B \to D$ be a \*-homomorphism from the algebraic tensor product. Assume `IsMaxCompletion j`. Here `IsMaxCompletion j` means: $j$ has dense range, and for every $x \in A \odot B$, $\|j(x)\|$ is the least upper bound of $\{\|\rho(x)\|\}$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras (of the same universe), i.e. $\|j(x)\|$ is the maximal C\*-norm $\|x\|_{\max}$ and $D$ is $A \otimes_{\max} B$. Let $\alpha : A \to C$ and $\beta : B \to C$ be \*-homomorphisms with commuting ranges. Then there is exactly one \*-homomorphism $\psi : D \to C$ with $\psi(j(a \otimes b)) = \alpha(a)\beta(b)$ for all $a, b$.
--
--   _Role:_ Proposition 3.3.7 (universal property of the maximal tensor product), in the form for pairs of commuting maps.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

theorem BrownOzawa337.commuting (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ a b, ψ (j (a ⊗ₜ[ℂ] b)) = α a * β b := by sorry
