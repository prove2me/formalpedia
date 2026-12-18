-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42999
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:18.665351+00:00
-- url     : https://prove2.me/submissions/6bc7fa09-7bd9-4885-b554-548893c32ba5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_49.hex_f0.Thm_OAI_UniversalTensorSquare_sg1589
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_ac.hex_8c.Thm_OAI_UniversalTensorSquare_sg11219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,8,6,5,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,6,4,4,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1589 _root_.OAI.UniversalTensorSquare.sg14467
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11219

end UniversalTensorSquare
end
end OAI
