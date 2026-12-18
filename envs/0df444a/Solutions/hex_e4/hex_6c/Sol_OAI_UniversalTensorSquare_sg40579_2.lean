-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40579
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:19.54028+00:00
-- url     : https://prove2.me/submissions/754c2adf-4ee9-4ded-82f5-fb82d1b7166c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_71.hex_d8.Thm_OAI_UniversalTensorSquare_sg14616
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,5,5,5,5,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [8,5,5,5,5,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg14616
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20640

end UniversalTensorSquare
end
end OAI
