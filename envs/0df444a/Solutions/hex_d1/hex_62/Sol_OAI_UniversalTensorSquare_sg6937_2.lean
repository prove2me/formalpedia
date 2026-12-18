-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6937
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:35.376071+00:00
-- url     : https://prove2.me/submissions/c2542b5c-31da-4430-b848-8d03106d53c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_3e.Thm_OAI_UniversalTensorSquare_sg1500
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1500 _root_.OAI.UniversalTensorSquare.sg589

end UniversalTensorSquare
end
end OAI
