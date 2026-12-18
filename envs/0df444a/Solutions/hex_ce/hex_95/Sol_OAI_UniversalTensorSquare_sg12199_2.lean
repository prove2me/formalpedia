-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12199
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:38.303413+00:00
-- url     : https://prove2.me/submissions/5a3b5cbf-5e75-412b-bcaf-c981274b76c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_89.hex_9e.Thm_OAI_UniversalTensorSquare_sg428
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,3,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,2,2,2,2,1,1] [10,3,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg428
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15

end UniversalTensorSquare
end
end OAI
