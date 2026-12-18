-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:21.243454+00:00
-- url     : https://prove2.me/submissions/545a8638-87eb-440f-b99b-5797228bc656

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [8,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [6,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg55

end UniversalTensorSquare
end
end OAI
