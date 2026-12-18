-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30998
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:17.061227+00:00
-- url     : https://prove2.me/submissions/78a5751d-5654-4551-83e1-475510807bd4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_d3.hex_a1.Thm_OAI_UniversalTensorSquare_sg15533
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,4,1,1] [3,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg55
  have h34 : RowSquare [8,6,3,2,2,2,2,2,2,2,1,1] [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15533 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
