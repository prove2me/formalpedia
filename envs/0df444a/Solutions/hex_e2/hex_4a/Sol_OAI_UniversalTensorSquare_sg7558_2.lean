-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7558
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:38.636092+00:00
-- url     : https://prove2.me/submissions/66cc9659-7d36-46a2-a329-750fa4f6b4c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,4,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg588 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
