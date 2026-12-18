-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:17.678565+00:00
-- url     : https://prove2.me/submissions/205ba5d3-383f-4e90-91e3-d376a4a2d5fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_28.hex_f6.Thm_OAI_UniversalTensorSquare_sg9871

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,4,3,3,3,3,3,3,3] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,5,5,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9871

end UniversalTensorSquare
end
end OAI
