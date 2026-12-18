-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26507
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:31.069355+00:00
-- url     : https://prove2.me/submissions/54021fc0-d01f-4fbe-99eb-b9e04fee05e2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_16.hex_fe.Thm_OAI_UniversalTensorSquare_sg5438
import Theorems.hex_65.hex_e0.Thm_OAI_UniversalTensorSquare_sg6906

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,4,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [10,3,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5438
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6906

end UniversalTensorSquare
end
end OAI
