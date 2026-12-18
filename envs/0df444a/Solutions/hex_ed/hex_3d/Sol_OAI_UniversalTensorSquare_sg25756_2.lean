-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25756
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:37.054007+00:00
-- url     : https://prove2.me/submissions/04e4d7a2-e867-4657-84ed-ba39662d3175

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_fa.hex_75.Thm_OAI_UniversalTensorSquare_sg6002
import Theorems.hex_32.hex_74.Thm_OAI_UniversalTensorSquare_sg11500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,3,3,3,3,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1] [6,5,5,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6002
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11500

end UniversalTensorSquare
end
end OAI
