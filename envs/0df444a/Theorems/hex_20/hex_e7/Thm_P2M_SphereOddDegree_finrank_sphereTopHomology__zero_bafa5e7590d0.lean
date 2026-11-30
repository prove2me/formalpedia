-- Prove2me | Theorems.hex_20.hex_e7.Thm_P2M_SphereOddDegree_finrank_sphereTopHomology__zero_bafa5e7590d0
-- name    : P2M_SphereOddDegree_finrank_sphereTopHomology__zero_bafa5e7590d0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:58:27.758738+00:00
-- url     : https://prove2.me/theorems/20e7fa9c-666a-46aa-b1c0-93a80eab59c4
-- title:
--   P2 M Sphere Odd Degree finrank sphere Top Homology  zero bafa5e7590d0: P2 M Sphere Odd Degree finrank sphere Top Homology  zero bafa5e7590d0
-- statement:
--   The P2 M Sphere Odd Degree finrank sphere Top Homology  zero bafa5e7590d0 construction uses the P2 M Sphere Odd Degree finrank sphere Top Homology  zero bafa5e7590d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L157-L169
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L157-L169

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open Limits

theorem P2M_SphereOddDegree_finrank_sphereTopHomology__zero_bafa5e7590d0 :
    Module.finrank ℤ (sphereTopHomologyℤ 0) = 2 := by sorry

alias «SphereOddDegree».«finrank_sphereTopHomologyℤ_zero» := P2M_SphereOddDegree_finrank_sphereTopHomology__zero_bafa5e7590d0
