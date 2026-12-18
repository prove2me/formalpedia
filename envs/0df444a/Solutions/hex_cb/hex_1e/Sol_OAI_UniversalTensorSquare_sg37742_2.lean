-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37742
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:18.295863+00:00
-- url     : https://prove2.me/submissions/dd99f3b7-cdf3-4349-b105-0b02d341c593

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg26
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_0d.hex_22.Thm_OAI_UniversalTensorSquare_sg16399

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,6,6,5,5,4,4,1,1,1,1] := by
  have h12 : RowSquare [9,8,3,2,1,1,1,1,1,1,1,1,1] [5,4,4,4,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg26 _root_.OAI.UniversalTensorSquare.sg12925
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16399

end UniversalTensorSquare
end
end OAI
