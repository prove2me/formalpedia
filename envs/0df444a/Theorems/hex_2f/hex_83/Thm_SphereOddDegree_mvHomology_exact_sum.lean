-- Prove2me | Theorems.hex_2f.hex_83.Thm_SphereOddDegree_mvHomology_exact_sum
-- name    : SphereOddDegree.mvHomology_exact_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:01.34444+00:00
-- url     : https://prove2.me/theorems/2f83f39f-b3db-5c8c-9e86-c53090c3883c
-- title:
--   Sphere Odd Degree: mv Homology exact sum
-- statement:
--   **Exactness at `H_n(U) ⊕ H_n(V)`** in the Mayer–Vietoris sequence:
--   `H_n(U ∩ V) → H_n(U) ⊕ H_n(V) → H_n(C_*^{U,V}(X))`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L111-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean#L111-L116

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.mvHomology_exact_sum (U V : Opens X) (hUV : U ⊔ V = ⊤) (i : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).f i)
      (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).g i)
      (by rw [← HomologicalComplex.homologyMap_comp, (mvShortComplex R U V hUV).zero,
        HomologicalComplex.homologyMap_zero])).Exact := by sorry
