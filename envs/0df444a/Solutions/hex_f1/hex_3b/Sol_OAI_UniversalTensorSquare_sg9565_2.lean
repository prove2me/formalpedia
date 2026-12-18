-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9565
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:53.94076+00:00
-- url     : https://prove2.me/submissions/9b44f9a0-f79b-440a-bf43-4653cb42851a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_31.Thm_OAI_UniversalTensorSquare_sg1419
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1419 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
