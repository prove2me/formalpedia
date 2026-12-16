-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1638
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:36.353299+00:00
-- url     : https://prove2.me/submissions/9d045c80-9419-4e41-bc6c-64c197ff8773

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1] [4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg35

end UniversalTensorSquare
end
end OAI
