-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7963
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.545838+00:00
-- url     : https://prove2.me/submissions/e8777896-5e64-4a44-af1f-a71017d09aaa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_25.hex_05.Thm_OAI_UniversalTensorSquare_sg1637

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,5,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg1637

end UniversalTensorSquare
end
end OAI
