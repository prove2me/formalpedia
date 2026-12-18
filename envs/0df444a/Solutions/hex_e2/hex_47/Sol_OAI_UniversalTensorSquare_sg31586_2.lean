-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31586
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:44.412453+00:00
-- url     : https://prove2.me/submissions/15c924b2-c31d-453d-97fb-44287e409d79

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_22.hex_a9.Thm_OAI_UniversalTensorSquare_sg10379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,8,6,5,5,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10379

end UniversalTensorSquare
end
end OAI
