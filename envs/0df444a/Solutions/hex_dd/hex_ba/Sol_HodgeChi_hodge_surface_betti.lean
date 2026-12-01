-- Prove2me | solution 1 for HodgeChi.hodge_surface_betti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:54.673833+00:00
-- url     : https://prove2.me/submissions/3dd6c0dc-77d8-4bdd-8e0e-3d4b1049953e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) :
    3 * (d ^ 3 - 4 * d ^ 2 + 6 * d) = 6 + (d - 1) * (d - 2) * (d - 3) + h11_num d := by
  unfold h11_num; ring
end HodgeChi
