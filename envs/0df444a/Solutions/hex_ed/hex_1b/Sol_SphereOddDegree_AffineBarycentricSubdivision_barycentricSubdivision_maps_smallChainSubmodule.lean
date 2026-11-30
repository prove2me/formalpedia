-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivision_maps_smallChainSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:51.460141+00:00
-- url     : https://prove2.me/submissions/e76e62a9-3991-4606-9449-25ab7cfd1c92

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Theorems.hex_70.hex_18.Thm_SphereOddDegree_AffineBarycentricSubdivision_IsSmallSimplex_barycentricSubdivSimplex
import Theorems.hex_2f.hex_71.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator_sum
import Theorems.hex_ac.hex_f0.Thm_SphereOddDegree_chainGenerator_mem_smallChainSubmodule


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X 𝒰 n,
      (barycentricSubdivisionLinearMap R X n).hom c ∈ smallChainSubmodule R X 𝒰 n := by
  intro c hc
  have hle : smallChainSubmodule R X 𝒰 n ≤ Submodule.comap (barycentricSubdivisionLinearMap R X n).hom (smallChainSubmodule R X 𝒰 n) := by
    refine Submodule.span_le.mpr ?_
    rintro c ⟨σ, hσ, rfl⟩
    show (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ) ∈ smallChainSubmodule R X 𝒰 n
    rw [barycentricSubdivisionLinearMap_generator_sum]
    exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ (chainGenerator_mem_smallChainSubmodule (IsSmallSimplex.barycentricSubdivSimplex hσ π))
  exact hle hc
end SphereOddDegree.AffineBarycentricSubdivision
