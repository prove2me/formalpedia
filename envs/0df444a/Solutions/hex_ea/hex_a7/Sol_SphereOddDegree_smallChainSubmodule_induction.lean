-- Prove2me | solution 1 for SphereOddDegree.smallChainSubmodule_induction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:39:31.201322+00:00
-- url     : https://prove2.me/submissions/2d59dc13-af9d-404f-8684-f2b89f95e0ad

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution
    {𝒰 : OpenCoverData X} {n : ℕ}
    {p : singularChainGroup R X n → Prop}
    (mem : ∀ σ : singularSimplices X n, IsSmallSimplex 𝒰 σ → p (chainGenerator R X n σ))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (a : R) x, p x → p (a • x))
    {c : singularChainGroup R X n} (hc : c ∈ smallChainSubmodule R X 𝒰 n) :
    p c := by
  refine Submodule.span_induction (p := fun x _ => p x) ?_ zero ?_ ?_ hc
  · rintro x ⟨σ, hσ, rfl⟩
    exact mem σ hσ
  · intro x y _ _ hx hy
    exact add x y hx hy
  · intro a x _ hx
    exact smul a x hx
end SphereOddDegree
