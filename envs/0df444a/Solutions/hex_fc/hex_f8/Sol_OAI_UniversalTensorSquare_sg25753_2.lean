-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25753
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:54.99553+00:00
-- url     : https://prove2.me/submissions/b0fa4dfd-24b1-428e-a4d6-4849494298e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_3f.hex_a8.Thm_OAI_UniversalTensorSquare_sg10375

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8415 _root_.OAI.UniversalTensorSquare.sg10375

end UniversalTensorSquare
end
end OAI
