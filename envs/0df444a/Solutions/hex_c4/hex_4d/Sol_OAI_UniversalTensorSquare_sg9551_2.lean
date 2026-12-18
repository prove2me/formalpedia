-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9551
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:22.782859+00:00
-- url     : https://prove2.me/submissions/dbb18228-b8b9-4c67-a23a-72db37f0e4eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_77.Thm_OAI_UniversalTensorSquare_sg1429
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,4,4,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1429 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
