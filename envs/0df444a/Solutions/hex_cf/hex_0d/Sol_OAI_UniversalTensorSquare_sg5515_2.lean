-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5515
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:53.838588+00:00
-- url     : https://prove2.me/submissions/dba6445d-dd44-4759-bbd2-d4f1ce6e3587

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_97.Thm_OAI_UniversalTensorSquare_sg2596
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,2,2,1] [5,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2596 _root_.OAI.UniversalTensorSquare.sg15

end UniversalTensorSquare
end
end OAI
