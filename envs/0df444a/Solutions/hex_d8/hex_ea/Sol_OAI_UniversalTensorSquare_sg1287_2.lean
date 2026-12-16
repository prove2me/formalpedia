-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1287
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:48.820659+00:00
-- url     : https://prove2.me/submissions/a87ed752-8152-4ac3-9359-f6b96f505dbe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_6b.hex_39.Thm_OAI_UniversalTensorSquare_sg115

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,1,1,1] [5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg115

end UniversalTensorSquare
end
end OAI
