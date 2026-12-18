-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9997
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.273167+00:00
-- url     : https://prove2.me/submissions/bd7b3a53-c80c-4933-bc0f-e2dc05adab8c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_25.Thm_OAI_UniversalTensorSquare_sg1391
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [8,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1391 _root_.OAI.UniversalTensorSquare.sg1336

end UniversalTensorSquare
end
end OAI
