-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42733
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:21.87087+00:00
-- url     : https://prove2.me/submissions/296cc924-9f8f-451f-a57d-8badaaa55c7b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_e8.hex_6f.Thm_OAI_UniversalTensorSquare_sg17843

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,6,6,5,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17843

end UniversalTensorSquare
end
end OAI
