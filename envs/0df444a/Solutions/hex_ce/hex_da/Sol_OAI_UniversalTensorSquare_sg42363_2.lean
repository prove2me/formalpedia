-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42363
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:10.135722+00:00
-- url     : https://prove2.me/submissions/1b4a55e2-6751-4713-a2c1-d5ffb3fc8c39

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f2.hex_4c.Thm_OAI_UniversalTensorSquare_sg13598
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,5,4,4,4,2,2,2,2,2,2] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [8,7,7,3,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg13598
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20708

end UniversalTensorSquare
end
end OAI
