-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16776
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:33.610931+00:00
-- url     : https://prove2.me/submissions/ba6af7f2-7b10-4fc0-86e9-ab42852e8490

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_d7.Thm_OAI_UniversalTensorSquare_sg4223
import Theorems.hex_46.hex_4d.Thm_OAI_UniversalTensorSquare_sg3576

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,7,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4223 _root_.OAI.UniversalTensorSquare.sg3576

end UniversalTensorSquare
end
end OAI
