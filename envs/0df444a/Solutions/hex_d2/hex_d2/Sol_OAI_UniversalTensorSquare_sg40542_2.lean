-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40542
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:11.60287+00:00
-- url     : https://prove2.me/submissions/fd9b02e4-ff98-4b20-8b71-2aab58960ade

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_00.hex_bb.Thm_OAI_UniversalTensorSquare_sg17607

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,6,6,5,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17607

end UniversalTensorSquare
end
end OAI
