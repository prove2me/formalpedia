-- Prove2me | solution 1 for V7.Stage8Main.amortFor_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:49:08.206024+00:00
-- url     : https://prove2.me/submissions/cab4a857-84e4-410e-beee-3e09883a3704

import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Theorems.hex_66.hex_64.Thm_V7_Stage2Resume_geometricTrialAmortization
import Theorems.hex_46.hex_d8.Thm_V7_geometricTrialAmortization


set_option autoImplicit true
open V7 V7.Stage8Main
open scoped BigOperators
namespace V7.Stage8Main
theorem _root_.solution (p : ℝ) (hp : 1 < p) : 0 < amortFor p hp :=
  (Classical.choose_spec
    ((Classical.choose_spec V7.geometricTrialAmortization).2 p hp)).1
end V7.Stage8Main
