-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41955
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:25.59539+00:00
-- url     : https://prove2.me/submissions/3c67f32f-ee01-4c62-963d-68344956d88c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_d4.hex_d5.Thm_OAI_UniversalTensorSquare_sg17744

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,7,7,4,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17744

end UniversalTensorSquare
end
end OAI
