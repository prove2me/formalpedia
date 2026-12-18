-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28773
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:57.481086+00:00
-- url     : https://prove2.me/submissions/d78e04cd-f2b5-4587-aed8-f49551b45e3b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_34.hex_b9.Thm_OAI_UniversalTensorSquare_sg21131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,3,3,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg67
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21131

end UniversalTensorSquare
end
end OAI
