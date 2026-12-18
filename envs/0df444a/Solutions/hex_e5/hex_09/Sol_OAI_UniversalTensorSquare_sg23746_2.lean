-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23746
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:18.768752+00:00
-- url     : https://prove2.me/submissions/7296e8e2-1dc7-43a4-b024-a6fddb71c1fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_c6.Thm_OAI_UniversalTensorSquare_sg8345
import Theorems.hex_3f.hex_2b.Thm_OAI_UniversalTensorSquare_sg10617

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,5,5,4,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8345 _root_.OAI.UniversalTensorSquare.sg10617

end UniversalTensorSquare
end
end OAI
