-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24674
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:05.399648+00:00
-- url     : https://prove2.me/submissions/4fe4fcc5-413d-4cce-a761-c2c523831e61

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_7f.hex_87.Thm_OAI_UniversalTensorSquare_sg11439
import Theorems.hex_0e.hex_84.Thm_OAI_UniversalTensorSquare_sg878

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,4,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,3,2,2,2,2,2,2,2,1,1] [14,3,3,3,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg718 _root_.OAI.UniversalTensorSquare.sg11439
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg878

end UniversalTensorSquare
end
end OAI
