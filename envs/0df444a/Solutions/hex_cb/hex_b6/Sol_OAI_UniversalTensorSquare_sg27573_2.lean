-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27573
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:44.119344+00:00
-- url     : https://prove2.me/submissions/60ede4c9-a301-4ae9-a7e0-91e8ad9d94f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_f1.hex_d9.Thm_OAI_UniversalTensorSquare_sg10244

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,7,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10244

end UniversalTensorSquare
end
end OAI
