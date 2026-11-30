-- Prove2me | Theorems.hex_43.hex_7e.Thm_P2M_SphereOddDegree_kroneckerMap_homology__1655882530bb
-- name    : P2M_SphereOddDegree_kroneckerMap_homology__1655882530bb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:02:15.623356+00:00
-- url     : https://prove2.me/theorems/437e4560-e450-5356-b4af-f2f690fb79d8
-- title:
--   P2 M Sphere Odd Degree kronecker Map homology  1655882530bb: P2 M Sphere Odd Degree kronecker Map homology  1655882530bb
-- statement:
--   The P2 M Sphere Odd Degree kronecker Map homology  1655882530bb construction uses the P2 M Sphere Odd Degree kronecker Map homology  1655882530bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L266-L270
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean#L266-L270

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree

theorem P2M_SphereOddDegree_kroneckerMap_homology__1655882530bb (X : TopCat.{0}) (n : ℕ) :
    (cochainCxZMod2 X).homologyπ n ≫ kroneckerMap X n = kroneckerCyclesMap X n := by sorry

alias «SphereOddDegree».«kroneckerMap_homologyπ» := P2M_SphereOddDegree_kroneckerMap_homology__1655882530bb
