-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:55.73332+00:00
-- url     : https://prove2.me/submissions/9a4663f4-7e1e-4b35-b95d-e609b8e7157d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1] [2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,1,1] [3,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg0

end UniversalTensorSquare
end
end OAI
