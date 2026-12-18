-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10336
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:16.496139+00:00
-- url     : https://prove2.me/submissions/e047377a-9cd2-4911-be02-d5bbac722329

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_55.hex_b6.Thm_OAI_UniversalTensorSquare_sg6927

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6927

end UniversalTensorSquare
end
end OAI
