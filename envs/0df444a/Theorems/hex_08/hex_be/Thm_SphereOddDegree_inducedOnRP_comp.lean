-- Prove2me | Theorems.hex_08.hex_be.Thm_SphereOddDegree_inducedOnRP_comp
-- name    : SphereOddDegree.inducedOnRP_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:24.6994+00:00
-- url     : https://prove2.me/theorems/08be1938-1afc-425b-befa-4e7b547d579d
-- title:
--   Sphere Odd Degree: induced On RP comp
-- statement:
--   Descent is functorial: it sends a composite of odd maps to the composite of
--   the descended maps.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L298-L308
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L298-L308

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_comp
    {n : ℕ}
    {f g : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hg : IsOddMap g) :
    (inducedOnRP g hg).comp (inducedOnRP f hf)
      = inducedOnRP (g.comp f) (hg.comp hf) := by sorry
