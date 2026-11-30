-- Prove2me | Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
-- name    : SphereOddDegree.proj_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:32:51.103053+00:00
-- url     : https://prove2.me/theorems/11f182f9-5ad0-4b88-aac3-d482c564d5c2
-- title:
--   Sphere Odd Degree: proj apply
-- statement:
--   The Sphere Odd Degree construction uses the proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L79-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L79-L81

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_apply {n : ℕ} (x : Sphere n) :
    proj n x = Quotient.mk' x := by sorry

attribute [defeq] SphereOddDegree.proj_apply
