-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30442
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:27.963614+00:00
-- url     : https://prove2.me/submissions/e0860416-454f-4e29-a659-45789ffa6920

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_e9.hex_b0.Thm_OAI_UniversalTensorSquare_sg6891
import Theorems.hex_d3.hex_fd.Thm_OAI_UniversalTensorSquare_sg10227

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,6,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [5,4,2,2,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6891
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10227

end UniversalTensorSquare
end
end OAI
