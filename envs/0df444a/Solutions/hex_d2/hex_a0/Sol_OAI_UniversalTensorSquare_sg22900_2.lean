-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22900
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:28.746406+00:00
-- url     : https://prove2.me/submissions/7cc43a0a-18c4-426e-af80-c66c05d52c9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_91.hex_99.Thm_OAI_UniversalTensorSquare_sg14723
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,2,2,2,2,2,1,1] [8,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg14723
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg877

end UniversalTensorSquare
end
end OAI
