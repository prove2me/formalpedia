-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21822
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:55.651568+00:00
-- url     : https://prove2.me/submissions/50472a8d-8026-4489-a15c-fb9afe056a07

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_06.hex_31.Thm_OAI_UniversalTensorSquare_sg7312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,5,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7312

end UniversalTensorSquare
end
end OAI
