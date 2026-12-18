-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:44.965939+00:00
-- url     : https://prove2.me/submissions/a59f3d9a-0c8f-4911-b916-dd6c30865774

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_a8.hex_f1.Thm_OAI_UniversalTensorSquare_sg17293

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,5,5,5,5,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20531 _root_.OAI.UniversalTensorSquare.sg17293

end UniversalTensorSquare
end
end OAI
