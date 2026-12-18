-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:28.416789+00:00
-- url     : https://prove2.me/submissions/37b50f31-c7ef-488d-9dbf-7c7bfb5c196c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,6,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
