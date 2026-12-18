-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7675
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:02.449486+00:00
-- url     : https://prove2.me/submissions/57d63914-a19f-453c-896c-cae6806798c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_ef.hex_bc.Thm_OAI_UniversalTensorSquare_sg6245

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6245

end UniversalTensorSquare
end
end OAI
