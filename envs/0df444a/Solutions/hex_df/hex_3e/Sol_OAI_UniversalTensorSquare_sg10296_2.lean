-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10296
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:45.959132+00:00
-- url     : https://prove2.me/submissions/fc9f50de-55d7-4133-8c17-f5ae9d63f26d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1336 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
