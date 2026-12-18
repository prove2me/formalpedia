-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25205
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:37.51417+00:00
-- url     : https://prove2.me/submissions/ca30690a-4fb2-465e-91f4-56c506bd81c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240
import Theorems.hex_d7.hex_90.Thm_OAI_UniversalTensorSquare_sg9745

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,4,3,2,2,2,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7240
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9745

end UniversalTensorSquare
end
end OAI
