-- Prove2me | solution 1 for SphereOddDegree.mvHomology_exact_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:18.771821+00:00
-- url     : https://prove2.me/submissions/ead99892-92eb-4e18-b992-b3465b5e74ed

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris

set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (ShortComplex.mk ((mvShortExact R U V hUV).δ i j hij)
      (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).f j)
      ((mvShortExact R U V hUV).δ_comp i j hij)).Exact :=
  (mvShortExact R U V hUV).homology_exact₁ i j hij
end SphereOddDegree
