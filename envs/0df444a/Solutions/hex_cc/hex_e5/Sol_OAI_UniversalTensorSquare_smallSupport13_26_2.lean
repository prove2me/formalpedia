-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:21.276775+00:00
-- url     : https://prove2.me/submissions/3314c17c-3733-426c-9298-b41a5d635361

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg26

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [8,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2,2,2] [6,2] 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg26

end UniversalTensorSquare
end
end OAI
