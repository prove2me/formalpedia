-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10223
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:58.388487+00:00
-- url     : https://prove2.me/submissions/d6d3989e-ff78-426d-988e-7817f71b54d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1330 _root_.OAI.UniversalTensorSquare.sg1336

end UniversalTensorSquare
end
end OAI
