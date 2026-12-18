-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26249
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:20.606669+00:00
-- url     : https://prove2.me/submissions/320b31fb-736a-4d82-a17a-9b3dbfeb59a9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_da.hex_2e.Thm_OAI_UniversalTensorSquare_sg7453
import Theorems.hex_f4.hex_a4.Thm_OAI_UniversalTensorSquare_sg5856

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,4,4,4,3,3,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [5,5,5,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg7453
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5856

end UniversalTensorSquare
end
end OAI
