-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:21.095418+00:00
-- url     : https://prove2.me/submissions/b32489c6-3836-46e1-9952-6dbf451726d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_df.hex_1f.Thm_OAI_UniversalTensorSquare_sg13998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,7,6,6,5,4,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,4,4,3,3,2,2,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20506
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13998

end UniversalTensorSquare
end
end OAI
