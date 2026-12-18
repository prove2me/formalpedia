-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38351
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:18.65813+00:00
-- url     : https://prove2.me/submissions/d8853534-c446-4f4d-a853-f17933bd5376

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_d4.hex_ae.Thm_OAI_UniversalTensorSquare_sg16165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,8,4,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,8,2,2,1,1,1,1,1,1,1,1,1] [6,5,3,3,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg42
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16165

end UniversalTensorSquare
end
end OAI
