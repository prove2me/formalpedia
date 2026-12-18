-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29374
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:26.016031+00:00
-- url     : https://prove2.me/submissions/8887bdd7-eeb6-4ee2-b0d9-758ace774281

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_36.hex_f3.Thm_OAI_UniversalTensorSquare_sg8480
import Theorems.hex_55.hex_9e.Thm_OAI_UniversalTensorSquare_sg10211

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,3,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8480 _root_.OAI.UniversalTensorSquare.sg10211

end UniversalTensorSquare
end
end OAI
