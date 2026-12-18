-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:10.530845+00:00
-- url     : https://prove2.me/submissions/61bcdd9a-c038-4a6d-a1a3-1d66883789a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_a4.hex_26.Thm_OAI_UniversalTensorSquare_sg10274

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10274

end UniversalTensorSquare
end
end OAI
