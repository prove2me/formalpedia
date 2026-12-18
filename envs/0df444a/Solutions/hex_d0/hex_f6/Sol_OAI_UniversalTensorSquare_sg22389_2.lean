-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22389
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:53.400511+00:00
-- url     : https://prove2.me/submissions/81459211-c304-4114-9f49-c73913a95299

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_e1.hex_4c.Thm_OAI_UniversalTensorSquare_sg7346

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,9,7,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7346

end UniversalTensorSquare
end
end OAI
