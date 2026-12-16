-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3234
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.382026+00:00
-- url     : https://prove2.me/submissions/afe1e0dd-bd22-49da-9a31-9f04afa9608c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151
import Theorems.hex_b5.hex_3f.Thm_OAI_UniversalTensorSquare_sg383

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,2,1,1,1,1,1] [8,7] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg151 _root_.OAI.UniversalTensorSquare.sg383

end UniversalTensorSquare
end
end OAI
