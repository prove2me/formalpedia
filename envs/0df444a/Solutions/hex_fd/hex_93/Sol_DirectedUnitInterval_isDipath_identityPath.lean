-- Prove2me | solution 1 for DirectedUnitInterval.isDipath_identityPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:19:26.323618+00:00
-- url     : https://prove2.me/submissions/78c19b63-a4d9-402b-b2be-4db548f86022

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval

set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval
namespace DirectedUnitInterval
theorem _root_.solution : IsDipath IdentityPath := fun _ _ hab => hab
end DirectedUnitInterval
