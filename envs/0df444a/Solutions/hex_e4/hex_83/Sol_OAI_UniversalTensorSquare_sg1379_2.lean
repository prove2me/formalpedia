-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1379
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:50.570107+00:00
-- url     : https://prove2.me/submissions/cd7e1db6-1ace-498b-81ce-9578458807e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1] [3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI
