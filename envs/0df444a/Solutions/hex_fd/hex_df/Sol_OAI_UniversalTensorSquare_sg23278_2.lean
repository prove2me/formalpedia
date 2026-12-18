-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23278
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.21649+00:00
-- url     : https://prove2.me/submissions/ba61ec82-ed18-4b30-b552-940b3119fe37

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_46.hex_da.Thm_OAI_UniversalTensorSquare_sg7407

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,3,3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7407

end UniversalTensorSquare
end
end OAI
