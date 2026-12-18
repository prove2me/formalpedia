-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.382639+00:00
-- url     : https://prove2.me/submissions/5aaa2c0c-4196-42ff-b6cb-d3cc7cacff80

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_8a.hex_6f.Thm_OAI_UniversalTensorSquare_sg236
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,4,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI
