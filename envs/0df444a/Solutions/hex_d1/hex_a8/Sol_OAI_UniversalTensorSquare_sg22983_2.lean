-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22983
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:30.272368+00:00
-- url     : https://prove2.me/submissions/e8682beb-9e60-4480-a98f-a9752c415ecf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_65.hex_0c.Thm_OAI_UniversalTensorSquare_sg6021
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,4,4,3,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,3,2,2,2,2,2,1,1] [13,4,3,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6021 _root_.OAI.UniversalTensorSquare.sg427
  have h34 : RowSquare [5,5,1] [3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg165
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
