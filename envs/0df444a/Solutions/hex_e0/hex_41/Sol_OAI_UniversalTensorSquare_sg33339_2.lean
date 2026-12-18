-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33339
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:18.081944+00:00
-- url     : https://prove2.me/submissions/2bf3797f-0114-4721-9063-5aa2ebd4d181

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg26
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_13.hex_1f.Thm_OAI_UniversalTensorSquare_sg16253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,7,4,3,2,2,2,1,1] := by
  have h12 : RowSquare [9,8,3,2,1,1,1,1,1,1,1,1,1] [5,4,4,4,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg26 _root_.OAI.UniversalTensorSquare.sg12925
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16253

end UniversalTensorSquare
end
end OAI
