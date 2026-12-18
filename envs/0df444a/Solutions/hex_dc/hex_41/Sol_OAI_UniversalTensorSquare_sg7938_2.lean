-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7938
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.088688+00:00
-- url     : https://prove2.me/submissions/af1581a0-371d-432c-afbe-9f863d426d5e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_b2.Thm_OAI_UniversalTensorSquare_sg535
import Theorems.hex_5e.hex_14.Thm_OAI_UniversalTensorSquare_sg1169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg535 _root_.OAI.UniversalTensorSquare.sg1169

end UniversalTensorSquare
end
end OAI
