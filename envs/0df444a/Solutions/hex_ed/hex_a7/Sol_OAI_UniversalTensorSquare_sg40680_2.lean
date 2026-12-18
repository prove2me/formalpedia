-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40680
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:49.313756+00:00
-- url     : https://prove2.me/submissions/29d6561c-f194-4120-946a-8db3e02b79e4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_ba.hex_f1.Thm_OAI_UniversalTensorSquare_sg17842

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,8,6,5,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17842

end UniversalTensorSquare
end
end OAI
