-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:24.795216+00:00
-- url     : https://prove2.me/submissions/9e0d70d4-3cd7-4d8c-a882-03735881555c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_83.hex_68.Thm_OAI_UniversalTensorSquare_sg3309

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,1,1,1,1,1,1] [4,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg3309

end UniversalTensorSquare
end
end OAI
