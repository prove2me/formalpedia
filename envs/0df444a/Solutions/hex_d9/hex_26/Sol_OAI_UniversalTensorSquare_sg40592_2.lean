-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40592
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:17.286497+00:00
-- url     : https://prove2.me/submissions/256c4f5a-2336-48b0-9e5e-a269b942bfa5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_94.hex_fe.Thm_OAI_UniversalTensorSquare_sg18701

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,6,5,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18701

end UniversalTensorSquare
end
end OAI
