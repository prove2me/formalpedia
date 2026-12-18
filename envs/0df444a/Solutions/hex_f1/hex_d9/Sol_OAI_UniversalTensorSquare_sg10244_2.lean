-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10244
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:42.429965+00:00
-- url     : https://prove2.me/submissions/08d095cd-47b6-422b-b225-e87c7cf060b2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1332 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
