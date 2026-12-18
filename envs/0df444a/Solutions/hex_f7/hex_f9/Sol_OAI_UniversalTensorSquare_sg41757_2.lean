-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41757
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:39.408422+00:00
-- url     : https://prove2.me/submissions/96fe3a48-90bc-46b3-be12-fb915c7951dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_13.hex_24.Thm_OAI_UniversalTensorSquare_sg17730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,7,7,6,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17730

end UniversalTensorSquare
end
end OAI
