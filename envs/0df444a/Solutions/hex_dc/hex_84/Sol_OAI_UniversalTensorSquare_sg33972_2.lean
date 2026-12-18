-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:18.939172+00:00
-- url     : https://prove2.me/submissions/b1056e31-cb61-4ca2-9d9e-3b14be8df7a9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_64.hex_fc.Thm_OAI_UniversalTensorSquare_sg16763

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,8,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20633 _root_.OAI.UniversalTensorSquare.sg16763

end UniversalTensorSquare
end
end OAI
