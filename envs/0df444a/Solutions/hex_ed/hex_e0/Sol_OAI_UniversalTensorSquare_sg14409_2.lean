-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14409
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:18.422925+00:00
-- url     : https://prove2.me/submissions/83a4a228-dbca-4ddc-bbd7-6f06bbfd2508

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_00.hex_ea.Thm_OAI_UniversalTensorSquare_sg5672

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,2,2,2,2,2,1,1] [6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [5,4] [5,4] 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg5672

end UniversalTensorSquare
end
end OAI
