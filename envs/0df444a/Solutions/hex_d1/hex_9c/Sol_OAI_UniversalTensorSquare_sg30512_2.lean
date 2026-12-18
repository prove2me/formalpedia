-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30512
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:40.769915+00:00
-- url     : https://prove2.me/submissions/132d6596-b820-486e-ad1f-752db841c14a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_a6.hex_aa.Thm_OAI_UniversalTensorSquare_sg10300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,4,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10300

end UniversalTensorSquare
end
end OAI
