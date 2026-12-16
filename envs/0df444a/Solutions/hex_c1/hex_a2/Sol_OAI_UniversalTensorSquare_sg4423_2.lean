-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4423
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:24.009492+00:00
-- url     : https://prove2.me/submissions/0bea5822-95eb-43db-b792-be6f69c668b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_ba.Thm_OAI_UniversalTensorSquare_sg2260
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,1,1,1,1,1] [4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2260 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
