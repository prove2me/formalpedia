-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:28.611466+00:00
-- url     : https://prove2.me/submissions/f6dbc500-2af1-4479-8418-f68d0a034a4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_6b.hex_e1.Thm_OAI_UniversalTensorSquare_sg10260

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,5,4,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10260

end UniversalTensorSquare
end
end OAI
