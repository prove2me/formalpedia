-- Prove2me | solution 1 for HodgeChi.b3_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:36.133168+00:00
-- url     : https://prove2.me/submissions/fb8be3c9-b0ca-4f1d-a12c-d52fc941dbce

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
import Theorems.hex_93.hex_ed.Thm_HodgeChi_chi3_par

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) : Even (4 - chi3 d) := by
  obtain ⟨r, hr⟩ := chi3_par d
  exact ⟨2 - r, by omega⟩
end HodgeChi
