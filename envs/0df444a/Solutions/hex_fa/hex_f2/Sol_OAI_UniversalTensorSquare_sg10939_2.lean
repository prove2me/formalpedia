-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10939
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:17.920534+00:00
-- url     : https://prove2.me/submissions/9d9157d7-1f3e-4c59-8414-4585404c733c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3f.hex_27.Thm_OAI_UniversalTensorSquare_sg50
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [7,4,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [3,3,1,1,1,1] [7,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg50 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg1639

end UniversalTensorSquare
end
end OAI
