-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24792
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:05.440486+00:00
-- url     : https://prove2.me/submissions/d9801753-143b-4846-9590-01574e57ea8a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_a7.hex_de.Thm_OAI_UniversalTensorSquare_sg9716

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,3,3,3,3,3,3,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5261
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9716

end UniversalTensorSquare
end
end OAI
