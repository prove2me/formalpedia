-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19207
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.269464+00:00
-- url     : https://prove2.me/submissions/0b0851ad-86d0-4a78-82e4-bec54e5e26be

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_4c.hex_03.Thm_OAI_UniversalTensorSquare_sg14232

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,3,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,5,5,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14232

end UniversalTensorSquare
end
end OAI
