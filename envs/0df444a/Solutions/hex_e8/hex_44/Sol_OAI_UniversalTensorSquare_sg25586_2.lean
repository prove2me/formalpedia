-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25586
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:45.183876+00:00
-- url     : https://prove2.me/submissions/0df2dff4-d273-4e5b-9fe8-508e6a280b86

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_68.hex_1a.Thm_OAI_UniversalTensorSquare_sg10230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,5,5,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10230

end UniversalTensorSquare
end
end OAI
