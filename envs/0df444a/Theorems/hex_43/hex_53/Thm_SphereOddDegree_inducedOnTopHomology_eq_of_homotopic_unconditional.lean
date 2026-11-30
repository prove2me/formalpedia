-- Prove2me | Theorems.hex_43.hex_53.Thm_SphereOddDegree_inducedOnTopHomology_eq_of_homotopic_unconditional
-- name    : SphereOddDegree.inducedOnTopHomology_eq_of_homotopic_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:18.871235+00:00
-- url     : https://prove2.me/theorems/4353af33-327d-41ba-a903-7db917617c82
-- title:
--   Sphere Odd Degree: induced On Top Homology eq of homotopic unconditional
-- statement:
--   **Homotopy invariance of the induced top-homology endomorphism (unconditional).**
--   Homotopic self-maps `f, g : C(Sphere n, Sphere n)` induce the same endomorphism of
--   `Hₙ(TopCat.sphere n; ℤ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/DegreeHomotopyInvariance.lean#L21-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/DegreeHomotopyInvariance.lean#L21-L24

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnTopHomology_eq_of_homotopic_unconditional
    {n : ℕ} {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    inducedOnTopHomology f = inducedOnTopHomology g := by sorry
