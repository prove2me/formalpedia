-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42604
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:04.636834+00:00
-- url     : https://prove2.me/submissions/c544d8e5-9a84-4fcb-b712-1f6f23a9d566

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_a0.hex_fc.Thm_OAI_UniversalTensorSquare_sg20152

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,7,7,5,4,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg20152

end UniversalTensorSquare
end
end OAI
