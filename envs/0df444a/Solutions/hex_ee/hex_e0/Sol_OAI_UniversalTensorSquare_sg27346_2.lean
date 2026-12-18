-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27346
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:36.236017+00:00
-- url     : https://prove2.me/submissions/a0574adb-0939-4534-8a8b-719c95632c91

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_9e.hex_3e.Thm_OAI_UniversalTensorSquare_sg10403

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,3,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10403

end UniversalTensorSquare
end
end OAI
