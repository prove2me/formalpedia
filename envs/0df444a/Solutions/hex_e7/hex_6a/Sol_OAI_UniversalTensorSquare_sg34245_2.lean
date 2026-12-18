-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:59.393498+00:00
-- url     : https://prove2.me/submissions/556d0617-1b6e-4d49-9715-54c9f3216413

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_e2.Thm_OAI_UniversalTensorSquare_sg20651
import Theorems.hex_e9.hex_32.Thm_OAI_UniversalTensorSquare_sg16662

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,8,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20651 _root_.OAI.UniversalTensorSquare.sg16662

end UniversalTensorSquare
end
end OAI
