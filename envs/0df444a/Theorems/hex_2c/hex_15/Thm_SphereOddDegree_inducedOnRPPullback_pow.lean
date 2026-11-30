-- Prove2me | Theorems.hex_2c.hex_15.Thm_SphereOddDegree_inducedOnRPPullback_pow
-- name    : SphereOddDegree.inducedOnRPPullback_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:23:10.202661+00:00
-- url     : https://prove2.me/theorems/2c155fe4-c0b5-57d2-887d-e0199e70818e
-- title:
--   Sphere Odd Degree: induced On RPPullback pow
-- statement:
--   **Cohomology-level cup-power naturality for the descended odd map on `RP n`.**
--   `fbar^*(aⁿ) = (fbar^* a)ⁿ` for a degree-one class `a ∈ H¹(RP n; F₂)` and the
--   descended odd map `fbar = inducedOnRP f hf`.
--
--   This is the `RP n`-specialized form of `cohPullback_cupPowZMod2`, stated directly
--   in terms of `inducedOnRPPullback`. Together with a fixed-point hypothesis
--   `fbar^* a = a` it yields `inducedOnRP_cohPullback_cupPow_fixed`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L256-L260
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L256-L260

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_pow {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n 1) (k : ℕ) :
    (inducedOnRPPullback f hf k).hom (cupPowZMod2 a k)
      = cupPowZMod2 ((inducedOnRPPullback f hf 1).hom a) k := by sorry
