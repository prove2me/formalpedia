-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.chainGenerator_span_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:08.698258+00:00
-- url     : https://prove2.me/submissions/3eb20709-d0f7-4040-a31e-2a49abf5966a

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (chainGenerator R X n)) = ⊤ := by
  have hq_zero : (ModuleCat.ofHom (Submodule.mkQ (Submodule.span R (Set.range (chainGenerator R X n)))) : (singularChainGroup R X n) ⟶ ModuleCat.of R ((singularChainGroup R X n) ⧸ Submodule.span R (Set.range (chainGenerator R X n)))) = 0 := by
    apply Sigma.hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show Submodule.Quotient.mk (chainGenerator R X n σ) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_range_self σ)
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  rw [← Submodule.Quotient.mk_eq_zero]
  have h_val := congr_arg (fun (f : (singularChainGroup R X n) ⟶ ModuleCat.of R ((singularChainGroup R X n) ⧸ Submodule.span R (Set.range (chainGenerator R X n)))) => f.hom x) hq_zero
  exact h_val
end SphereOddDegree.AffineBarycentricSubdivision
