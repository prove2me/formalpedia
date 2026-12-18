-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23709
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:17.542835+00:00
-- url     : https://prove2.me/submissions/cd7ee5c5-e516-478e-b531-1cb8cd5e7421

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_a8.hex_2c.Thm_OAI_UniversalTensorSquare_sg10250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,4,4,4,4,4,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8415 _root_.OAI.UniversalTensorSquare.sg10250

end UniversalTensorSquare
end
end OAI
