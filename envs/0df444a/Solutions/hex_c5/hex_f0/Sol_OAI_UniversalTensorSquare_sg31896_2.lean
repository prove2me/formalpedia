-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31896
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:05.042517+00:00
-- url     : https://prove2.me/submissions/7118e031-b135-4958-b6b6-ba558debed2f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71
import Theorems.hex_da.hex_15.Thm_OAI_UniversalTensorSquare_sg21135

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [14,10,2,2,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [7,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg71
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21135

end UniversalTensorSquare
end
end OAI
