-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:36.144899+00:00
-- url     : https://prove2.me/submissions/9ce5f18f-b2d1-44ea-8c6d-756712ab4c80

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_8f.hex_7f.Thm_OAI_UniversalTensorSquare_sg235
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [10,4,4,4,3,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [2,2,1,1,1,1,1,1] [10] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg235
  have h34 : RowSquare [8,6,3,2,1,1,1,1,1,1] [5,5,5,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
