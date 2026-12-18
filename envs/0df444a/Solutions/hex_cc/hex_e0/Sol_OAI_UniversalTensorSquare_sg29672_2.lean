-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29672
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:04.551737+00:00
-- url     : https://prove2.me/submissions/941d6e11-1780-489d-889b-bf8d2c03c176

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_61.hex_08.Thm_OAI_UniversalTensorSquare_sg10477

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10477

end UniversalTensorSquare
end
end OAI
