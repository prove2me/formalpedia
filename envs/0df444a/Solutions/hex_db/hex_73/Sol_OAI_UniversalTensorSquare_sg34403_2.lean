-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34403
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:12.364229+00:00
-- url     : https://prove2.me/submissions/9ec600c9-9c8e-46dc-85e7-a93e76fc889b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649
import Theorems.hex_0e.hex_c5.Thm_OAI_UniversalTensorSquare_sg16674

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,7,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20649 _root_.OAI.UniversalTensorSquare.sg16674

end UniversalTensorSquare
end
end OAI
