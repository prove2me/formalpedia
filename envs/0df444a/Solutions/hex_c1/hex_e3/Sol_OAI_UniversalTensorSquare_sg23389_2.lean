-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23389
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:51.564686+00:00
-- url     : https://prove2.me/submissions/2c1b8fa5-b14c-48c5-befd-e2bb2da0baf5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427
import Theorems.hex_4c.hex_03.Thm_OAI_UniversalTensorSquare_sg7765

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1] [10,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg427
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg7765

end UniversalTensorSquare
end
end OAI
