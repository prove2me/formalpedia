-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31135
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:52.049737+00:00
-- url     : https://prove2.me/submissions/fad68bea-aa46-42eb-9478-4503fe2e08b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_1a.Thm_OAI_UniversalTensorSquare_sg960
import Theorems.hex_85.hex_20.Thm_OAI_UniversalTensorSquare_sg21139

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg960 _root_.OAI.UniversalTensorSquare.sg21139

end UniversalTensorSquare
end
end OAI
