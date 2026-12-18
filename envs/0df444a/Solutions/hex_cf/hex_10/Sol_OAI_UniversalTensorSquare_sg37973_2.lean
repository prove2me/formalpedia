-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37973
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:38.68342+00:00
-- url     : https://prove2.me/submissions/fe8e056d-22e8-4291-b89a-ff416030526e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_f6.hex_6b.Thm_OAI_UniversalTensorSquare_sg17423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,7,7,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17423

end UniversalTensorSquare
end
end OAI
