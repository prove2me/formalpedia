-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19743
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:47.473007+00:00
-- url     : https://prove2.me/submissions/3fe9a225-7e46-4a89-861a-f221f30cae45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_61.hex_e8.Thm_OAI_UniversalTensorSquare_sg14364

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,8,6,6,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14364

end UniversalTensorSquare
end
end OAI
