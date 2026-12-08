-- Prove2me | Theorems.hex_17.hex_b5.Thm_SteeringCondExp_lemma_4
-- name    : SteeringCondExp.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:55.037872+00:00
-- url     : https://prove2.me/theorems/17b5f3f0-169d-5f62-ac5d-7179a2d5c815
-- title:
--   Lemma 4 — positive maps onto order intervals factor as isomorphism ∘ conditional expectation
-- statement:
--   Let $\beta:M\to N$ be a faithful normal unital positive map between JBW\*-algebras. Equivalent:
--   (a) $\beta$ maps $[0,1]_M$ onto $[0,1]_N$;
--   (b) $\hat\beta=\beta|_{\mathrm{MD}(\beta)}$ is a J\*-isomorphism of $\mathrm{MD}(\beta)$ onto $N$;
--   (c) $\beta$ admits a normal unital positive right inverse.
--   If these hold, $E=\hat\beta^{-1}\circ\beta$ is a conditional expectation of $M$ onto $\mathrm{MD}(\beta)$ and $\beta=\hat\beta\circ E$ (25). If $M,N$ are von Neumann algebras and $\beta$ is completely positive, the equivalent properties make $\hat\beta$ a \*-isomorphism.
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
--   - encoding: M, N von Neumann algebras (as JBW*-algebras with a ∘ b = ½(ab + ba)) → types carrying a C*-algebra structure and a JBW*-structure on the same Banach *-space with jmul a b = ½(ab + ba) (IsWStar); reason: a C*-algebra with a predual is a W*-algebra, i.e. (Sakai) a von Neumann algebra
--   - encoding: E = β̂⁻¹ ∘ β → the map E with E x ∈ MD(β) and β(E x) = β(x) for all x (unique since β̂ is injective), asserted to exist and be a conditional expectation onto MD(β); reason: this is the defining property of β̂⁻¹ ∘ β; β = β̂ ∘ E is the clause β(E x) = β(x)
--   - encoding: β̂ is a *-isomorphism (von Neumann case) → MD(β) is closed under the associative product and β(ab) = β(a)β(b) on MD(β) (bijectivity is (b)); reason: a bijective multiplicative *-preserving linear map is a *-isomorphism
-- source:
--   arXiv:2608.10783v1, Lemma 4, p. 12 (PDF page 12)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

universe u v

namespace SteeringCondExp

/-- Lemma 4 (arXiv:2608.10783v1, p. 12): for a faithful normal unital positive map `β : M → N`
between JBW*-algebras the following are equivalent:
(a) `β` maps `[0, 1]_M` onto `[0, 1]_N`;
(b) the restriction `β̂ = β|_{MD(β)}` is a J*-isomorphism of `MD(β)` onto `N`;
(c) `β` admits a normal unital positive right inverse.
If these hold, `E = β̂⁻¹ ∘ β` (the unique map with `E x ∈ MD(β)`, `β(E x) = β(x)`) is a normal
conditional expectation of `M` onto `MD(β)` and `β = β̂ ∘ E` (25). If `M, N` are von Neumann
algebras and `β` is completely positive, the equivalent properties make `β̂` a *-isomorphism. -/
theorem lemma_4 :
    (∀ {M : Type u} {N : Type v}
      [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
      [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
      [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
      [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
      (β : M →ₗ[ℂ] N), IsFaithfulMap β → IsNUP β →
      List.TFAE
        [β '' unitInterval M = unitInterval N,
         Set.BijOn β (MD β) Set.univ ∧
           (∀ a ∈ MD β, ∀ b ∈ MD β, β (jmul a b) = jmul (β a) (β b)) ∧
           (∀ a ∈ MD β, β (star a) = star (β a)),
         ∃ γ : N →ₗ[ℂ] M, IsNUP γ ∧ ∀ y, β (γ y) = y] ∧
      (β '' unitInterval M = unitInterval N →
        ∃ E : M →ₗ[ℂ] M, (∀ x, E x ∈ MD β ∧ β (E x) = β x) ∧
          IsCondExpOnto Set.univ (MD β) jone E)) ∧
    (∀ {M : Type u} {N : Type v} [CStarAlgebra M] [JBWStarAlgebra M] [CStarAlgebra N]
      [JBWStarAlgebra N], IsWStar M → IsWStar N →
      ∀ (β : M →ₗ[ℂ] N), IsFaithfulMap β → IsNUP β → IsCP β →
        β '' unitInterval M = unitInterval N →
        ∀ a ∈ MD β, ∀ b ∈ MD β, a * b ∈ MD β ∧ β (a * b) = β a * β b) := by sorry

end SteeringCondExp
