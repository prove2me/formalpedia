-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39274
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:56.962858+00:00
-- url     : https://prove2.me/submissions/89973a75-7fa5-4c9e-81e4-67c70ae836e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_82.hex_f5.Thm_OAI_UniversalTensorSquare_sg18591

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,7,5,4,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18591

end UniversalTensorSquare
end
end OAI
