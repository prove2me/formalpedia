-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24788
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:05.056384+00:00
-- url     : https://prove2.me/submissions/90b9341d-4266-49a3-95a2-d336e2e90ece

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_54.hex_0e.Thm_OAI_UniversalTensorSquare_sg9980

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,3,3,3,3,2,2,2,2] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [4,4,4,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9980

end UniversalTensorSquare
end
end OAI
