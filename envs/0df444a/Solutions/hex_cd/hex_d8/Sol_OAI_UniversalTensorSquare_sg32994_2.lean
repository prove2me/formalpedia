-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32994
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.994151+00:00
-- url     : https://prove2.me/submissions/d9a134c9-6abb-40a3-ab3e-d62944601c70

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg26
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_ea.hex_a9.Thm_OAI_UniversalTensorSquare_sg16237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,7,6,2,2,2,2,1,1] := by
  have h12 : RowSquare [9,8,3,2,1,1,1,1,1,1,1,1,1] [5,4,4,4,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg26 _root_.OAI.UniversalTensorSquare.sg12925
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16237

end UniversalTensorSquare
end
end OAI
