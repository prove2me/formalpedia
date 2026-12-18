-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:11.490165+00:00
-- url     : https://prove2.me/submissions/2f817806-a7d5-409e-b15d-0e2c5250e9d8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [7,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [5,1,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg10

end UniversalTensorSquare
end
end OAI
