-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:46.620314+00:00
-- url     : https://prove2.me/submissions/4170b37e-ad6c-43cd-b82e-4f5d194897ab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_1b.Thm_OAI_UniversalTensorSquare_sg8564
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8564 _root_.OAI.UniversalTensorSquare.sg10105

end UniversalTensorSquare
end
end OAI
