-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23483
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:59.69986+00:00
-- url     : https://prove2.me/submissions/454bd6af-152c-4c11-b6f9-fc13f1489abd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_10.hex_38.Thm_OAI_UniversalTensorSquare_sg6148
import Theorems.hex_48.hex_df.Thm_OAI_UniversalTensorSquare_sg7768

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,4,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6148 _root_.OAI.UniversalTensorSquare.sg7768

end UniversalTensorSquare
end
end OAI
