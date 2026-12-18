-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:41.388469+00:00
-- url     : https://prove2.me/submissions/6abace04-3bde-43fe-8ad9-6644df28a952

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_47.hex_4b.Thm_OAI_UniversalTensorSquare_sg16333

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,7,3,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16333

end UniversalTensorSquare
end
end OAI
