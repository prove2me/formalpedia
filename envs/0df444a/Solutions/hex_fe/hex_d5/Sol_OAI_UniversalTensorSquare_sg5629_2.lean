-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5629
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:56.191524+00:00
-- url     : https://prove2.me/submissions/e0a9e5e3-734e-45b2-a8b2-3f8a7adb8db0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371
import Theorems.hex_13.hex_f1.Thm_OAI_UniversalTensorSquare_sg909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1,1,1,1,1,1,1] [7,7,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg371 _root_.OAI.UniversalTensorSquare.sg909

end UniversalTensorSquare
end
end OAI
