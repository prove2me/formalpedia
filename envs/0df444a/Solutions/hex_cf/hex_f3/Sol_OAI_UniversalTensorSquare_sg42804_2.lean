-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42804
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:19.958399+00:00
-- url     : https://prove2.me/submissions/66590e2e-e796-4275-83d5-5b7765192f1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_85.hex_b9.Thm_OAI_UniversalTensorSquare_sg13990

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,7,7,6,6,6,4,4,3,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,5,5,3,3,2,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20518
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13990

end UniversalTensorSquare
end
end OAI
