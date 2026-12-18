-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31209
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:04.899701+00:00
-- url     : https://prove2.me/submissions/a1ddadee-1677-4cae-91d2-cee6f9cb217f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_da.hex_15.Thm_OAI_UniversalTensorSquare_sg21135

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,4,4,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg67
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21135

end UniversalTensorSquare
end
end OAI
