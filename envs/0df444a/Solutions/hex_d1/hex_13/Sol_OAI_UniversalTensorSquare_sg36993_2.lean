-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36993
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:59.050481+00:00
-- url     : https://prove2.me/submissions/0d2503de-97d9-43b2-a013-7ab24fce814f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_f7.hex_b8.Thm_OAI_UniversalTensorSquare_sg17375

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,7,6,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17375

end UniversalTensorSquare
end
end OAI
