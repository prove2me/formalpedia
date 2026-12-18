-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12702
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:32.938156+00:00
-- url     : https://prove2.me/submissions/bc4807ae-3b46-4c2a-9232-1f165d88751c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_76.hex_0a.Thm_OAI_UniversalTensorSquare_sg109
import Theorems.hex_49.hex_29.Thm_OAI_UniversalTensorSquare_sg5757

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,2,1,1,1,1,1,1,1] [8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg109 _root_.OAI.UniversalTensorSquare.sg5757

end UniversalTensorSquare
end
end OAI
