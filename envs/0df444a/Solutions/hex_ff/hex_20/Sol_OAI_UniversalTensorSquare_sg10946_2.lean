-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10946
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:00.297819+00:00
-- url     : https://prove2.me/submissions/f57aefc8-610c-41e1-b7fd-cb78578a2dc2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_92.Thm_OAI_UniversalTensorSquare_sg1638
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [7,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1638 _root_.OAI.UniversalTensorSquare.sg774

end UniversalTensorSquare
end
end OAI
