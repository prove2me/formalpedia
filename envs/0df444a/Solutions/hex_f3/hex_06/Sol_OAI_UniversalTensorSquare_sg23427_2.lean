-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23427
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.696386+00:00
-- url     : https://prove2.me/submissions/cb8600a5-837a-4904-850d-d15601a1879c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_e7.Thm_OAI_UniversalTensorSquare_sg6445
import Theorems.hex_73.hex_48.Thm_OAI_UniversalTensorSquare_sg6790

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6445 _root_.OAI.UniversalTensorSquare.sg6790

end UniversalTensorSquare
end
end OAI
