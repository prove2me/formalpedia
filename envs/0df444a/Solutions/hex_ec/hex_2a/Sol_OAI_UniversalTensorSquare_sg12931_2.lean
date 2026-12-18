-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12931
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.628488+00:00
-- url     : https://prove2.me/submissions/41ceb1f4-bbfb-4294-b8b4-9b219a34e8ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_72.Thm_OAI_UniversalTensorSquare_sg4165
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4165 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
