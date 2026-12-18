-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41733
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:11.006644+00:00
-- url     : https://prove2.me/submissions/79fa805c-a77c-4adc-bb3a-fd10f4c4193f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_23.hex_43.Thm_OAI_UniversalTensorSquare_sg475
import Theorems.hex_fb.hex_01.Thm_OAI_UniversalTensorSquare_sg15608
import Theorems.hex_2d.hex_f2.Thm_OAI_UniversalTensorSquare_sg11227

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,7,6,6,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,4,4,4,3,3,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg475 _root_.OAI.UniversalTensorSquare.sg15608
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11227

end UniversalTensorSquare
end
end OAI
