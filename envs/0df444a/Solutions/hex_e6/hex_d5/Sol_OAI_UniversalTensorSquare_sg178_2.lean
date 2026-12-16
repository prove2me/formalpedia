-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg178
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:16.087515+00:00
-- url     : https://prove2.me/submissions/fb1f5b88-ed9a-4ff8-a2be-1893c03682b1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,1,1,1] [1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg25

end UniversalTensorSquare
end
end OAI
