-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31512
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:27.589217+00:00
-- url     : https://prove2.me/submissions/75a7e29f-f0a1-49cb-934b-9eb5ac1b0ed1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_74.hex_38.Thm_OAI_UniversalTensorSquare_sg10297

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,7,6,5,5,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10297

end UniversalTensorSquare
end
end OAI
