-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23425
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.307135+00:00
-- url     : https://prove2.me/submissions/3274eead-abab-424c-8d1f-95d98a204f7f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_b3.hex_47.Thm_OAI_UniversalTensorSquare_sg4637
import Theorems.hex_ce.hex_ca.Thm_OAI_UniversalTensorSquare_sg8715

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,2,2,1,1] := by
  have h12 : RowSquare [5,3,3,2,1,1,1,1,1] [5,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg4637
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8715

end UniversalTensorSquare
end
end OAI
