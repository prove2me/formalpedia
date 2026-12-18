-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:52.678548+00:00
-- url     : https://prove2.me/submissions/d0d5feda-6824-4033-8f51-bce7677c3d89

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_07.hex_99.Thm_OAI_UniversalTensorSquare_sg15611
import Theorems.hex_75.hex_36.Thm_OAI_UniversalTensorSquare_sg19290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,7,7,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [5,4,3,3,3,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15611
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19290

end UniversalTensorSquare
end
end OAI
