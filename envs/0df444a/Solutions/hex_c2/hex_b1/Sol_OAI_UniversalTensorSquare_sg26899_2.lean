-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26899
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:23.943481+00:00
-- url     : https://prove2.me/submissions/3cd4f63b-6ffd-4d83-bbbe-58da01b1035f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_41.hex_01.Thm_OAI_UniversalTensorSquare_sg6394
import Theorems.hex_6b.hex_37.Thm_OAI_UniversalTensorSquare_sg5854

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [8,3,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg6394
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5854

end UniversalTensorSquare
end
end OAI
