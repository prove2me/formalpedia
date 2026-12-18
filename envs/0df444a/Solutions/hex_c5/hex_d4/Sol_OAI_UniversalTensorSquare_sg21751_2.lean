-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21751
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:10.145606+00:00
-- url     : https://prove2.me/submissions/7312543c-aa81-4b4c-bd25-945d49678a59

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_3d.hex_3d.Thm_OAI_UniversalTensorSquare_sg6186

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,6,4,4,3,2] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [4,3,3,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6154
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6186

end UniversalTensorSquare
end
end OAI
