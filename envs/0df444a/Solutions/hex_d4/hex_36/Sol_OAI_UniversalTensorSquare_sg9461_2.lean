-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9461
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:20.845155+00:00
-- url     : https://prove2.me/submissions/92b19488-6865-44e8-9e74-735d23f19374

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [4,4,4,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1756 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
