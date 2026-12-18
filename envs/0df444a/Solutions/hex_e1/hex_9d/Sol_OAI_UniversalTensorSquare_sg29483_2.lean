-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29483
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:33.986211+00:00
-- url     : https://prove2.me/submissions/3417fc23-db3f-40c4-919a-07808d4be7a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b9.hex_18.Thm_OAI_UniversalTensorSquare_sg8476
import Theorems.hex_96.hex_d6.Thm_OAI_UniversalTensorSquare_sg10220

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,4,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8476 _root_.OAI.UniversalTensorSquare.sg10220

end UniversalTensorSquare
end
end OAI
