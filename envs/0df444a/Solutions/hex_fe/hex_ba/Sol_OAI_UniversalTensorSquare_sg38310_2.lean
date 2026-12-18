-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38310
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:37.815132+00:00
-- url     : https://prove2.me/submissions/68c0ff7c-030a-41f6-a478-3fa870dee6b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_ba.hex_b2.Thm_OAI_UniversalTensorSquare_sg17290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,7,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17290

end UniversalTensorSquare
end
end OAI
