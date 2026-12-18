-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37958
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:35.901937+00:00
-- url     : https://prove2.me/submissions/e521a984-4812-4a17-8d2b-14b1ba8755ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_02.hex_57.Thm_OAI_UniversalTensorSquare_sg16278

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,7,6,5,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16278

end UniversalTensorSquare
end
end OAI
