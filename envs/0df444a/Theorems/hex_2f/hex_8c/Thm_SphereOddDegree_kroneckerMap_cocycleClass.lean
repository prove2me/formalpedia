-- Prove2me | Theorems.hex_2f.hex_8c.Thm_SphereOddDegree_kroneckerMap_cocycleClass
-- name    : SphereOddDegree.kroneckerMap_cocycleClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:42.994012+00:00
-- url     : https://prove2.me/theorems/2f8c989c-30e0-5eb9-a963-5a51194415ef
-- title:
--   Sphere Odd Degree: kronecker Map cocycle Class
-- statement:
--   The Sphere Odd Degree construction uses the kronecker Map cocycle Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L272-L294
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L272-L294

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.kroneckerMap_cocycleClass (X : TopCat.{0}) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) X n) (hφ : cochainCoboundary (ZMod 2) X n φ = 0) :
    (kroneckerMap X n).hom (cocycleClass X n φ hφ)
      = (kroneckerFunctional X n φ hφ).hom := by sorry
