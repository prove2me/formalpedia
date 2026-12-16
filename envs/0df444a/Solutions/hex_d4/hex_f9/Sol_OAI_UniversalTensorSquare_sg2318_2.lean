-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2318
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:06.77532+00:00
-- url     : https://prove2.me/submissions/3b6257a4-fb81-434c-928c-0d6fba89c184

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_bf.hex_1c.Thm_OAI_UniversalTensorSquare_sg181

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1] [3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg181

end UniversalTensorSquare
end
end OAI
