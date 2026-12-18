-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36312
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:52.337072+00:00
-- url     : https://prove2.me/submissions/6ece9aee-cb24-4932-aea7-79c1fe99b7e2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_07.hex_99.Thm_OAI_UniversalTensorSquare_sg15611
import Theorems.hex_49.hex_19.Thm_OAI_UniversalTensorSquare_sg19272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,8,5,4,3,2,1,1,1,1] := by
  have h12 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [5,4,3,3,3,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15611
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19272

end UniversalTensorSquare
end
end OAI
