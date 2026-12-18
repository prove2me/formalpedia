-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30346
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:18.491973+00:00
-- url     : https://prove2.me/submissions/cfd433ff-c94b-4678-b0c4-03e637545da8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_9a.hex_fa.Thm_OAI_UniversalTensorSquare_sg10291

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,4,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10291

end UniversalTensorSquare
end
end OAI
