-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38810
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:50.989523+00:00
-- url     : https://prove2.me/submissions/50d694ac-3bf7-4e16-bc9b-87017dcca62f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_1d.hex_be.Thm_OAI_UniversalTensorSquare_sg17312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,5,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17312

end UniversalTensorSquare
end
end OAI
