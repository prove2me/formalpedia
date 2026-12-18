-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24652
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:20.266588+00:00
-- url     : https://prove2.me/submissions/b288b458-8665-43b6-a8d9-29ac87d7c887

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240
import Theorems.hex_f2.hex_3e.Thm_OAI_UniversalTensorSquare_sg10032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7240
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10032

end UniversalTensorSquare
end
end OAI
