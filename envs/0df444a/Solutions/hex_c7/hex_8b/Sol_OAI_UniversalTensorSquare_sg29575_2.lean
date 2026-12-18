-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29575
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:42.962887+00:00
-- url     : https://prove2.me/submissions/f2ed4d0d-d72b-4234-9a31-bc24399ac413

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_9d.Thm_OAI_UniversalTensorSquare_sg8532
import Theorems.hex_fe.hex_36.Thm_OAI_UniversalTensorSquare_sg10131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,3,3,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8532 _root_.OAI.UniversalTensorSquare.sg10131

end UniversalTensorSquare
end
end OAI
