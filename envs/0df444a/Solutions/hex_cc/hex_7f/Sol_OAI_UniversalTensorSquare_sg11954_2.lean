-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11954
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:47.411493+00:00
-- url     : https://prove2.me/submissions/5c074504-36c2-41f2-83a2-2d5fd62cd577

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg809 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI
