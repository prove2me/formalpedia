-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:38.49699+00:00
-- url     : https://prove2.me/submissions/4854fa74-7f18-4ce0-b45e-0fd4fe087208

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_89.hex_9e.Thm_OAI_UniversalTensorSquare_sg428
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,4,3,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,2,2,2,2,1,1] [10,3,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg428
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13

end UniversalTensorSquare
end
end OAI
