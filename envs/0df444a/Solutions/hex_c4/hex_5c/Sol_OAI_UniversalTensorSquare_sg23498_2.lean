-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23498
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:59.719771+00:00
-- url     : https://prove2.me/submissions/5863a312-3d9a-4588-bb5a-fd1b02cb2d25

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_80.hex_ea.Thm_OAI_UniversalTensorSquare_sg7374

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,6,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7374

end UniversalTensorSquare
end
end OAI
