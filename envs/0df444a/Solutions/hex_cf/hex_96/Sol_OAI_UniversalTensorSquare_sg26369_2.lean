-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26369
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:19.892961+00:00
-- url     : https://prove2.me/submissions/5cf38b19-7ba1-41bb-8a96-0a9edd55c44d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_f0.hex_39.Thm_OAI_UniversalTensorSquare_sg5490
import Theorems.hex_2c.hex_d1.Thm_OAI_UniversalTensorSquare_sg9169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,3,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [8,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5490
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9169

end UniversalTensorSquare
end
end OAI
