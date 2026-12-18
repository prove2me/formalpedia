-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:36.201657+00:00
-- url     : https://prove2.me/submissions/f88e26c0-225d-46a5-95d3-7f1caf509fe5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fa.hex_1b.Thm_OAI_UniversalTensorSquare_sg6315
import Theorems.hex_44.hex_b3.Thm_OAI_UniversalTensorSquare_sg7395

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,3,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6315 _root_.OAI.UniversalTensorSquare.sg7395

end UniversalTensorSquare
end
end OAI
