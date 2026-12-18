-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33646
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:59.804041+00:00
-- url     : https://prove2.me/submissions/592e9138-b39f-4122-ba68-eba0eb57ca28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_bd.hex_82.Thm_OAI_UniversalTensorSquare_sg18038

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,8,8,8,4,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18038

end UniversalTensorSquare
end
end OAI
