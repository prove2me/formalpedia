-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40221
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:42.334523+00:00
-- url     : https://prove2.me/submissions/b800b912-b2d7-4a93-9128-297db6b34b13

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_90.hex_26.Thm_OAI_UniversalTensorSquare_sg18082

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,6,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18082

end UniversalTensorSquare
end
end OAI
