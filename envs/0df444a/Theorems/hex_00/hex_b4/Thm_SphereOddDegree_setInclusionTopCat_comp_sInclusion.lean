-- Prove2me | Theorems.hex_00.hex_b4.Thm_SphereOddDegree_setInclusionTopCat_comp_sInclusion
-- name    : SphereOddDegree.setInclusionTopCat_comp_sInclusion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:51.334979+00:00
-- url     : https://prove2.me/theorems/00b4d764-9282-55fa-af94-603867559e0d
-- title:
--   Sphere Odd Degree: set Inclusion Top Cat comp s Inclusion
-- statement:
--   The Sphere Odd Degree construction uses the set Inclusion Top Cat comp s Inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L143-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0PathConnected.lean#L143-L146

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.setInclusionTopCat_comp_sInclusion (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    setInclusionTopCat X S T h ≫ sInclusion T = sInclusion S := by sorry
