-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38368
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:39.97768+00:00
-- url     : https://prove2.me/submissions/dc3b455f-2f5c-45c0-ad6e-b892ae296f4f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_64.hex_0b.Thm_OAI_UniversalTensorSquare_sg17422

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,8,5,4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17422

end UniversalTensorSquare
end
end OAI
