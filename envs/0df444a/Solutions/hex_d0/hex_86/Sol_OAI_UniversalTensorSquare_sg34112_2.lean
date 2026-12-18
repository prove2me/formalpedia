-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34112
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:00.667635+00:00
-- url     : https://prove2.me/submissions/a910ade6-c132-4758-ab60-687120e6a902

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_30.Thm_OAI_UniversalTensorSquare_sg840
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_98.hex_89.Thm_OAI_UniversalTensorSquare_sg8033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,5,4,3,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,4,3,2,1,1,1,1,1,1,1,1,1,1] [5,5,5,5,4,4,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg840 _root_.OAI.UniversalTensorSquare.sg20316
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8033

end UniversalTensorSquare
end
end OAI
