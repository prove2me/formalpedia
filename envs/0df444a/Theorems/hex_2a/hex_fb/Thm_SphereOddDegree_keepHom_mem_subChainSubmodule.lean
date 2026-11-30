-- Prove2me | Theorems.hex_2a.hex_fb.Thm_SphereOddDegree_keepHom_mem_subChainSubmodule
-- name    : SphereOddDegree.keepHom_mem_subChainSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:01:47.997043+00:00
-- url     : https://prove2.me/theorems/2afb3606-fba9-51bc-9d2c-a2922c558822
-- title:
--   Sphere Odd Degree: keep Hom mem sub Chain Submodule
-- statement:
--   The Sphere Odd Degree construction uses the keep Hom mem sub Chain Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L36-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean#L36-L57

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.keepHom_mem_subChainSubmodule {n : ℕ} {S T : Set X}
    [DecidablePred (IsSubordinate (X := X) S (n := n))]
    {c : singularChainGroup R X n} (hc : c ∈ subChainSubmodule R X T n) :
    (keepHom R X (IsSubordinate S)).hom c ∈ subChainSubmodule R X (S ∩ T) n := by sorry
