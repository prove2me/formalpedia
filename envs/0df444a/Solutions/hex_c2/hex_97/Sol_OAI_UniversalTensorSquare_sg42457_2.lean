-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42457
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:06.746697+00:00
-- url     : https://prove2.me/submissions/f8d596fb-29ab-46be-8a60-b25573e991cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_1f.hex_bb.Thm_OAI_UniversalTensorSquare_sg15644
import Theorems.hex_0d.hex_db.Thm_OAI_UniversalTensorSquare_sg17543

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,7,7,5,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,4,3,3,3,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15644
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg17543

end UniversalTensorSquare
end
end OAI
