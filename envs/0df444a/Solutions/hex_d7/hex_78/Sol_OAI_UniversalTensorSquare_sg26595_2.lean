-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26595
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:18.692611+00:00
-- url     : https://prove2.me/submissions/b3762bc3-6d83-4281-aa5e-cc27e39c981a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_ac.hex_03.Thm_OAI_UniversalTensorSquare_sg10489

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,2,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10489

end UniversalTensorSquare
end
end OAI
