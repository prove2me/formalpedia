-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29632
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:44.153527+00:00
-- url     : https://prove2.me/submissions/e81fe069-c065-46b7-9068-c5c8db19f38e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_5a.hex_d9.Thm_OAI_UniversalTensorSquare_sg10222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,4,4,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10222

end UniversalTensorSquare
end
end OAI
