-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20250
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.058419+00:00
-- url     : https://prove2.me/submissions/6aaab37f-d2f3-4016-b8d9-1b3484dc57b7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_ac.hex_8c.Thm_OAI_UniversalTensorSquare_sg11219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [11,6,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg11219

end UniversalTensorSquare
end
end OAI
