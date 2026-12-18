-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40630
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:51.853106+00:00
-- url     : https://prove2.me/submissions/bb50dc7a-1b9c-4547-b5c5-0c9fcd999e7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_dd.hex_9a.Thm_OAI_UniversalTensorSquare_sg13710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,7,6,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [7,6,3,3,3,3,3,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg20640
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13710

end UniversalTensorSquare
end
end OAI
