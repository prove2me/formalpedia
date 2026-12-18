-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7413
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.995759+00:00
-- url     : https://prove2.me/submissions/7da75aee-844e-44f6-8cf7-a0cf53935f76

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_3f.Thm_OAI_UniversalTensorSquare_sg383
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,6,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg383 _root_.OAI.UniversalTensorSquare.sg1756

end UniversalTensorSquare
end
end OAI
