-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30323
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:49.723002+00:00
-- url     : https://prove2.me/submissions/e27485a2-14ed-48f7-b301-aaaa8b9000f3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2d.hex_dc.Thm_OAI_UniversalTensorSquare_sg7250
import Theorems.hex_8c.hex_dd.Thm_OAI_UniversalTensorSquare_sg9909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,3,3,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7250
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9909

end UniversalTensorSquare
end
end OAI
