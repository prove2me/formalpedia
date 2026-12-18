-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35982
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:51.697482+00:00
-- url     : https://prove2.me/submissions/9ea060a9-2ea0-48c3-a775-2182b22a8d80

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_86.hex_89.Thm_OAI_UniversalTensorSquare_sg17540

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,6,5,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20531 _root_.OAI.UniversalTensorSquare.sg17540

end UniversalTensorSquare
end
end OAI
