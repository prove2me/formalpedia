-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9766
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:29.734218+00:00
-- url     : https://prove2.me/submissions/53446685-b152-44b1-af39-3450bd22e527

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_25.Thm_OAI_UniversalTensorSquare_sg1391
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,3,2,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1391 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
