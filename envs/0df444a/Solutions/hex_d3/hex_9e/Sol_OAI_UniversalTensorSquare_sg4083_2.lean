-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4083
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:21.056371+00:00
-- url     : https://prove2.me/submissions/e5f74ca0-9378-43b9-bbd1-6f243b63ab0b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_87.Thm_OAI_UniversalTensorSquare_sg1631
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1631 _root_.OAI.UniversalTensorSquare.sg13

end UniversalTensorSquare
end
end OAI
