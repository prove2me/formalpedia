-- Prove2me | solution 1 for V7.knownParameterAboveTwoUpper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:58.16722+00:00
-- url     : https://prove2.me/submissions/4cf845ee-5383-483d-bbcb-4584033b3490

import Definitions.hex_66.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTrial
import Definitions.hex_50.hex_72.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTheorem
import Theorems.hex_99.hex_7b.Thm_V7_Stage5AboveTwoLowerS5F_knownParameterAboveTwoUpper

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution : KnownParameterAboveTwoUpperStatement :=
  Stage5AboveTwoLowerS5F.knownParameterAboveTwoUpper
end V7
