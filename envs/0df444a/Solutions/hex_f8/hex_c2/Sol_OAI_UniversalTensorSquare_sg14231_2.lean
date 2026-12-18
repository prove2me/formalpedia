-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14231
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.907783+00:00
-- url     : https://prove2.me/submissions/f3a301ce-1589-490b-a062-f5cb360edf6f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6e.hex_25.Thm_OAI_UniversalTensorSquare_sg4988
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4988 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
