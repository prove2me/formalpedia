-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42870
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:37.137991+00:00
-- url     : https://prove2.me/submissions/7f773520-d238-49ba-9407-d69eedd2dc67

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_df.hex_84.Thm_OAI_UniversalTensorSquare_sg16286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,7,6,5,5,5,5,2,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,3,2,1,1,1,1,1,1,1,1,1] [7,3,3,3,3,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg15
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16286

end UniversalTensorSquare
end
end OAI
