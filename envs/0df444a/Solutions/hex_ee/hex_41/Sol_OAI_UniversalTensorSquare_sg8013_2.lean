-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8013
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:40.289648+00:00
-- url     : https://prove2.me/submissions/db4f9378-8e3c-4e0c-8e53-29688765342c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c5.hex_b7.Thm_OAI_UniversalTensorSquare_sg834
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,3,3,3,1] [4,4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg834 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
