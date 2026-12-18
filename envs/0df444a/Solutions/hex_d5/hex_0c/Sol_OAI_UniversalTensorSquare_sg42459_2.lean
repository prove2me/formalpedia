-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42459
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:02.60309+00:00
-- url     : https://prove2.me/submissions/e8905e52-cef3-4c83-89b8-af6b6d83ebf7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_2a.hex_98.Thm_OAI_UniversalTensorSquare_sg17466

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,7,7,6,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17466

end UniversalTensorSquare
end
end OAI
