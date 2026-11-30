-- Prove2me | solution 1 for SphereOddDegree.IsSmallSimplex.comp_of_range_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:13:02.970183+00:00
-- url     : https://prove2.me/submissions/1ec7eed8-831f-4df9-95cf-d2c234295372

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Theorems.hex_ba.hex_fc.Thm_SphereOddDegree_IsSmallSimplex_of_range_subset

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
namespace SphereOddDegree
namespace IsSmallSimplex
theorem _root_.solution {X : TopCat.{0}} {𝒰 : OpenCoverData X}
    {m n : ℕ} {σ : singularSimplices X n} {τ : singularSimplices X m}
    (φ : C(Delta m, Delta n))
    (hcomp : mvSimplexMap τ = (mvSimplexMap σ).comp φ)
    (hσ : IsSmallSimplex 𝒰 σ) :
    IsSmallSimplex 𝒰 τ := by
  refine hσ.of_range_subset ?_
  rw [hcomp]
  rintro _ ⟨y, rfl⟩
  exact ⟨φ y, rfl⟩
end IsSmallSimplex
end SphereOddDegree
