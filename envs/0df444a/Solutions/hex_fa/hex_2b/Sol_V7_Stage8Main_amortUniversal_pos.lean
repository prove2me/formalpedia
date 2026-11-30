-- Prove2me | solution 1 for V7.Stage8Main.amortUniversal_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:47:30.976039+00:00
-- url     : https://prove2.me/submissions/102a5872-5531-4fb7-a6f5-2605143daa08

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Theorems.hex_66.hex_64.Thm_V7_Stage2Resume_geometricTrialAmortization
import Theorems.hex_46.hex_d8.Thm_V7_geometricTrialAmortization


set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators
namespace V7.Stage8Main
theorem _root_.solution : 0 < amortUniversal :=
  (Classical.choose_spec V7.geometricTrialAmortization).1
end V7.Stage8Main
