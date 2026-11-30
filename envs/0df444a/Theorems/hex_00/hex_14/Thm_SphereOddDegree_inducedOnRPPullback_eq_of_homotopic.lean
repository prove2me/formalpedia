-- Prove2me | Theorems.hex_00.hex_14.Thm_SphereOddDegree_inducedOnRPPullback_eq_of_homotopic
-- name    : SphereOddDegree.inducedOnRPPullback_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:18:44.793592+00:00
-- url     : https://prove2.me/theorems/0014c3a7-eeae-5387-8f1f-062db6203eca
-- title:
--   Sphere Odd Degree: induced On RPPullback eq of homotopic
-- statement:
--   **Homotopy invariance for descended maps on `RP n` (unconditional).** If two
--   odd self-maps `f, g` of `S^n` descend to homotopic self-maps of `RP n`, their
--   pullbacks on `H^k(RP n; F₂)` agree.
--
--   The hypothesis is phrased on the descended maps `inducedOnRP f hf` and
--   `inducedOnRP g hg` (their `Homotopic`ness on `RP n`), since a homotopy on the
--   sphere need not be odd and hence need not descend on its own.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L188-L195
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L188-L195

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

theorem SphereOddDegree.inducedOnRPPullback_eq_of_homotopic {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (hf : IsOddMap f) (hg : IsOddMap g)
    (h : ContinuousMap.Homotopic (inducedOnRP f hf) (inducedOnRP g hg)) (k : ℕ) :
    inducedOnRPPullback f hf k = inducedOnRPPullback g hg k := by sorry
