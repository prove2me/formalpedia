-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1327
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:48.946535+00:00
-- url     : https://prove2.me/submissions/8378fc90-685d-4ebb-b516-e0ee1aa71baf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_e3.hex_77.Thm_OAI_UniversalTensorSquare_sg269

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg269

end UniversalTensorSquare
end
end OAI
