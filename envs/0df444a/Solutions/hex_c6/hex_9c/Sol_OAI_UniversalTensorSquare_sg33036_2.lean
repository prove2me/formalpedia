-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.415086+00:00
-- url     : https://prove2.me/submissions/fe71af3d-af79-4f88-8ff8-a97f7817393b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_48.hex_84.Thm_OAI_UniversalTensorSquare_sg16689

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,8,5,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16689

end UniversalTensorSquare
end
end OAI
