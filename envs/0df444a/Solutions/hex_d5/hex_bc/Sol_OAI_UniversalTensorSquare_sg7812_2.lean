-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7812
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.331779+00:00
-- url     : https://prove2.me/submissions/6501f9df-36bf-454e-8fb2-a81a77c1c118

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_13.Thm_OAI_UniversalTensorSquare_sg789

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,2,2,2,2] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg789 _root_.OAI.UniversalTensorSquare.sg789

end UniversalTensorSquare
end
end OAI
