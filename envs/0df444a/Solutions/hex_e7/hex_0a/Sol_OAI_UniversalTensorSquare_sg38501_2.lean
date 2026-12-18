-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38501
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:11.442449+00:00
-- url     : https://prove2.me/submissions/7b5626d2-f20a-4ebb-bb01-8a636c68e8ab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_c0.hex_c3.Thm_OAI_UniversalTensorSquare_sg14328
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,5,5,4,3,3,1,1,1,1] := by
  have h12 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [10,6,6,4,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg14328
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18914

end UniversalTensorSquare
end
end OAI
