-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30166
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:13.293379+00:00
-- url     : https://prove2.me/submissions/eb311c76-b5aa-4c53-9529-18de47253256

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_a6.hex_b7.Thm_OAI_UniversalTensorSquare_sg6944

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,3,3,3,3,2,2,2,2] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,6,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6119 _root_.OAI.UniversalTensorSquare.sg10
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6944

end UniversalTensorSquare
end
end OAI
