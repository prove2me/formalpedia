-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:16.929008+00:00
-- url     : https://prove2.me/submissions/a9d52ee4-9a66-43fc-acc3-8c81e48e5242

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_af.Thm_OAI_UniversalTensorSquare_sg6418
import Theorems.hex_25.hex_d2.Thm_OAI_UniversalTensorSquare_sg6851

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6418 _root_.OAI.UniversalTensorSquare.sg6851

end UniversalTensorSquare
end
end OAI
