-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30535
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:21.723716+00:00
-- url     : https://prove2.me/submissions/389ce25b-8cf8-475f-8938-ec7c354eb866

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_b5.hex_c8.Thm_OAI_UniversalTensorSquare_sg958
import Theorems.hex_1d.hex_69.Thm_OAI_UniversalTensorSquare_sg11268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,5,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,2,2,1,1,1,1,1,1] [12,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg718 _root_.OAI.UniversalTensorSquare.sg958
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11268

end UniversalTensorSquare
end
end OAI
