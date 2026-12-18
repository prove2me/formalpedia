-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23637
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.055792+00:00
-- url     : https://prove2.me/submissions/a5b61357-af71-4c96-9645-bb8f6ffd9803

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_ed.Thm_OAI_UniversalTensorSquare_sg8400
import Theorems.hex_a1.hex_64.Thm_OAI_UniversalTensorSquare_sg7526

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,4,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8400 _root_.OAI.UniversalTensorSquare.sg7526

end UniversalTensorSquare
end
end OAI
