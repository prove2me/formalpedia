-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25806
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:10.601461+00:00
-- url     : https://prove2.me/submissions/7c2fff40-1d7e-416c-85ad-beb0e25a460c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_35.hex_1c.Thm_OAI_UniversalTensorSquare_sg10373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,5,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10373

end UniversalTensorSquare
end
end OAI
