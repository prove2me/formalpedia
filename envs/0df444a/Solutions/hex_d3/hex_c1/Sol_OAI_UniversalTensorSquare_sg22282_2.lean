-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:58.79548+00:00
-- url     : https://prove2.me/submissions/28c9690a-973c-454c-9256-36b0c9ae2b32

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_cd.hex_76.Thm_OAI_UniversalTensorSquare_sg3912
import Theorems.hex_e5.hex_ca.Thm_OAI_UniversalTensorSquare_sg6772

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,6,6,3,2,2,1,1,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [6,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg3912
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6772

end UniversalTensorSquare
end
end OAI
