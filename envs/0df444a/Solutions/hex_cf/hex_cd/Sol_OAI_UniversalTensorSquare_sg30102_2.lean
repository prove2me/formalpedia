-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:47.242194+00:00
-- url     : https://prove2.me/submissions/59ed6656-2ca9-4ca9-a409-d9ac7ea989f8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_02.hex_88.Thm_OAI_UniversalTensorSquare_sg10287

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,4,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10287

end UniversalTensorSquare
end
end OAI
