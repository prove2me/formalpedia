-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35334
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:09.833084+00:00
-- url     : https://prove2.me/submissions/c841be99-f0a8-4f9e-9701-c11e09ba2923

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_42.hex_3a.Thm_OAI_UniversalTensorSquare_sg17345

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,10,6,4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17345

end UniversalTensorSquare
end
end OAI
