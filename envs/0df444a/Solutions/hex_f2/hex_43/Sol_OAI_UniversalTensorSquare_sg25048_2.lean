-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:26.297488+00:00
-- url     : https://prove2.me/submissions/eddfc906-6187-469f-aad7-815a2d899b52

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_b6.hex_9a.Thm_OAI_UniversalTensorSquare_sg10243

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,7,4,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10243

end UniversalTensorSquare
end
end OAI
