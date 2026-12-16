-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6784
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:55.021988+00:00
-- url     : https://prove2.me/submissions/3f7dddc5-62a0-4e2c-b52e-ead3f81414dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_a6.Thm_OAI_UniversalTensorSquare_sg961
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,4,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg961 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
