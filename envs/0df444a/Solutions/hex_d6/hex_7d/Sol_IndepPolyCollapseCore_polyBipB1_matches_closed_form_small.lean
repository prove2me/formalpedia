-- Prove2me | solution 1 for IndepPolyCollapseCore.polyBipB1_matches_closed_form_small
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:13:03.938641+00:00
-- url     : https://prove2.me/submissions/c1802e34-de21-438b-8297-a9936cc46e79

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    coeffAt (polyBipB1 7 5) 4 = (coeffBipB1 7 5 4 : Int) ∧
    coeffAt (polyBipB1 7 5) 6 = (coeffBipB1 7 5 6 : Int) :=
  ⟨rfl, rfl⟩
