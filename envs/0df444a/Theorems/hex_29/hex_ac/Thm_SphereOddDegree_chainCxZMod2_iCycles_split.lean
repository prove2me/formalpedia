-- Prove2me | Theorems.hex_29.hex_ac.Thm_SphereOddDegree_chainCxZMod2_iCycles_split
-- name    : SphereOddDegree.chainCxZMod2_iCycles_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:43.316779+00:00
-- url     : https://prove2.me/theorems/29acbadc-d8b4-5f49-8598-eb8defb9251b
-- title:
--   Sphere Odd Degree: chain Cx ZMod2 i Cycles split
-- statement:
--   The Sphere Odd Degree construction uses the chain Cx ZMod2 i Cycles split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L326-L334
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L326-L334

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.chainCxZMod2_iCycles_split (X : TopCat.{0}) (n : ℕ) :
    ∃ s : (chainCxZMod2 X).X n ⟶ (chainCxZMod2 X).cycles n,
      (chainCxZMod2 X).iCycles n ≫ s = 𝟙 ((chainCxZMod2 X).cycles n) := by sorry
