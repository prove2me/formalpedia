-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14296
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:37.287346+00:00
-- url     : https://prove2.me/submissions/f34dc08c-0dc4-480d-8e0a-00d21bccb3c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_27.Thm_OAI_UniversalTensorSquare_sg4492
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,4,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4492 _root_.OAI.UniversalTensorSquare.sg1377

end UniversalTensorSquare
end
end OAI
