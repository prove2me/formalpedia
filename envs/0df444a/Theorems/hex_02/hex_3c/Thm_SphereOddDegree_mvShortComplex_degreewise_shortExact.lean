-- Prove2me | Theorems.hex_02.hex_3c.Thm_SphereOddDegree_mvShortComplex_degreewise_shortExact
-- name    : SphereOddDegree.mvShortComplex_degreewise_shortExact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:48:43.428939+00:00
-- url     : https://prove2.me/theorems/023c87b2-0d55-5034-9cf7-6c294a482103
-- title:
--   Sphere Odd Degree: mv Short Complex degreewise short Exact
-- statement:
--   The Sphere Odd Degree construction uses the mv Short Complex degreewise short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietorisSES.lean#L332-L335
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietorisSES.lean#L332-L335

import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Definitions.hex_ea.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem SphereOddDegree.mvShortComplex_degreewise_shortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
      (mvShortComplex R U V hUV)).ShortExact := by sorry
