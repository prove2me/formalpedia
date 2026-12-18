-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:34.470286+00:00
-- url     : https://prove2.me/submissions/622d3435-b3e4-46a0-84b5-9d47c3aab3ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_2b.hex_1e.Thm_OAI_UniversalTensorSquare_sg18045

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,4,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18045

end UniversalTensorSquare
end
end OAI
