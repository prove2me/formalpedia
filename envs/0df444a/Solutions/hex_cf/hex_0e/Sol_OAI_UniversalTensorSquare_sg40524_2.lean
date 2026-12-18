-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40524
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:56.564388+00:00
-- url     : https://prove2.me/submissions/497da605-11b4-4d7c-89d4-b1fa8c58f5dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_de.hex_3a.Thm_OAI_UniversalTensorSquare_sg17555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,5,5,5,5,4,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17555

end UniversalTensorSquare
end
end OAI
