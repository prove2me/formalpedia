-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35900
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:41.424206+00:00
-- url     : https://prove2.me/submissions/d2626668-0c5f-4321-ae74-a4777eb63f76

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_2b.hex_a9.Thm_OAI_UniversalTensorSquare_sg17550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,5,5,5,5,5,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20531 _root_.OAI.UniversalTensorSquare.sg17550

end UniversalTensorSquare
end
end OAI
