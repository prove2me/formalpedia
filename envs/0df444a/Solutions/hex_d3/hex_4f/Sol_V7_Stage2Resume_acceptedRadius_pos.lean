-- Prove2me | solution 1 for V7.Stage2Resume.acceptedRadius_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:36:41.292057+00:00
-- url     : https://prove2.me/submissions/ffbdc86c-8693-46cb-9575-30fa2565bb90

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {G Ma Da : ℝ} (hG : 0 < G) (hMa : 0 < Ma)
    (hDa : Da = G / Ma) : 0 < Da := by
  rw [hDa]
  exact div_pos hG hMa
end V7.Stage2Resume
