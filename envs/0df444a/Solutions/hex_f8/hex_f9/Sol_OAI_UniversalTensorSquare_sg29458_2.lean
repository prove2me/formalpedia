-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:25.231821+00:00
-- url     : https://prove2.me/submissions/401f608f-59ab-455f-94c5-816ce41c9687

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_21.hex_91.Thm_OAI_UniversalTensorSquare_sg564
import Theorems.hex_85.hex_8c.Thm_OAI_UniversalTensorSquare_sg15544

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [3,3,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg564
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15544

end UniversalTensorSquare
end
end OAI
