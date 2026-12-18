-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:55.388778+00:00
-- url     : https://prove2.me/submissions/f0592719-df7f-42e4-98b5-7b0a1b8b642b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7b.hex_05.Thm_OAI_UniversalTensorSquare_sg9742

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,4,3,3,3,3,3,2] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,5,5,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9742

end UniversalTensorSquare
end
end OAI
