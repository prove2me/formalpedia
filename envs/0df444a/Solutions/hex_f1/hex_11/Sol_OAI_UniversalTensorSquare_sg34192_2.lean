-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34192
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:22.456552+00:00
-- url     : https://prove2.me/submissions/d5f1bf96-f668-4199-b812-6431d0fc1041

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_5e.hex_1c.Thm_OAI_UniversalTensorSquare_sg458
import Theorems.hex_2f.hex_96.Thm_OAI_UniversalTensorSquare_sg489

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,6,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,5,4,3,3,2,2,2,2,2,2,2,1,1] [9,9,8,7,5,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg458
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg489

end UniversalTensorSquare
end
end OAI
