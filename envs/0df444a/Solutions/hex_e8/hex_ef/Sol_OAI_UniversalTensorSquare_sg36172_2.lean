-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36172
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:42.073979+00:00
-- url     : https://prove2.me/submissions/7fc8e8cb-8ab4-438d-bc5c-a90dfacdc5da

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_ff.hex_7e.Thm_OAI_UniversalTensorSquare_sg17736

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,6,6,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17736

end UniversalTensorSquare
end
end OAI
