-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23627
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:00.854595+00:00
-- url     : https://prove2.me/submissions/a04e2c90-a47a-4984-b1b0-d1c1c45fb690

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e9.hex_b0.Thm_OAI_UniversalTensorSquare_sg6891
import Theorems.hex_c8.hex_9c.Thm_OAI_UniversalTensorSquare_sg8718

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6891 _root_.OAI.UniversalTensorSquare.sg8718

end UniversalTensorSquare
end
end OAI
