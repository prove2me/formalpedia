-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29981
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:23.980741+00:00
-- url     : https://prove2.me/submissions/af2dede6-8270-489f-8228-3725efb2e8df

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_20.hex_e1.Thm_OAI_UniversalTensorSquare_sg21226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,2,2,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1] [4,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg23
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21226

end UniversalTensorSquare
end
end OAI
