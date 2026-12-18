-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26517
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:13.826179+00:00
-- url     : https://prove2.me/submissions/71f5a6ae-854e-452e-b19d-7ee55ec06b0c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_20.hex_44.Thm_OAI_UniversalTensorSquare_sg10295

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,4,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10295

end UniversalTensorSquare
end
end OAI
