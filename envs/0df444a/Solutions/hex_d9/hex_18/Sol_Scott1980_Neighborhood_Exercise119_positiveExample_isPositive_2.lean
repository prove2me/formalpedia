-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise119.positiveExample_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:22.167127+00:00
-- url     : https://prove2.me/submissions/025a7712-c2f6-4691-86f5-4ee9639068d8

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119

set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise119
theorem _root_.solution : positiveExample.IsPositive := by
  intro X Y _ _
  exact Iff.rfl
end Scott1980.Neighborhood.Exercise119
