-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37943
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:35.894899+00:00
-- url     : https://prove2.me/submissions/ebf7f124-84a8-4998-99e2-7714a4609f8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_f6.hex_6b.Thm_OAI_UniversalTensorSquare_sg17423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,7,6,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17423

end UniversalTensorSquare
end
end OAI
