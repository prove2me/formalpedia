-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4255
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:20.234698+00:00
-- url     : https://prove2.me/submissions/5d9e9908-d295-475a-8179-aa186ae8e1e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_dd.hex_07.Thm_OAI_UniversalTensorSquare_sg483
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,3] [6,5,2,2,1] := by
  have h12 : RowSquare [4,2,2,2] [4,3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg483
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg67

end UniversalTensorSquare
end
end OAI
