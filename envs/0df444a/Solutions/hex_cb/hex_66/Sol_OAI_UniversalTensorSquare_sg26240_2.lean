-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26240
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:04.905074+00:00
-- url     : https://prove2.me/submissions/6909c2da-c716-479b-8f34-94f53e97aebb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_93.hex_5d.Thm_OAI_UniversalTensorSquare_sg10290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,4,3,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10290

end UniversalTensorSquare
end
end OAI
