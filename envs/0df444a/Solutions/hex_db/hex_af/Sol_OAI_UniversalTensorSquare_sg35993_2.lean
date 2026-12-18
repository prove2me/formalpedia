-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35993
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:29:00.004176+00:00
-- url     : https://prove2.me/submissions/5d65c7e3-3444-44f5-bfc7-9ccbe9a77a0b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_e4.hex_30.Thm_OAI_UniversalTensorSquare_sg13721

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,6,5,5,4,2,2,2,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,5,4,4,3,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20531
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13721

end UniversalTensorSquare
end
end OAI
