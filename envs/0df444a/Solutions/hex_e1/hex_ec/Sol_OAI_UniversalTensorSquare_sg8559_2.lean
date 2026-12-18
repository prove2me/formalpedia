-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8559
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:38.42453+00:00
-- url     : https://prove2.me/submissions/3ff7bce9-2fe3-498e-a282-f7f366f9139f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [4,4,4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1001 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
