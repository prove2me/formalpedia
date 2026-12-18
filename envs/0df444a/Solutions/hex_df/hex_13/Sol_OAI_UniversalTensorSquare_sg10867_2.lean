-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10867
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:49:59.786819+00:00
-- url     : https://prove2.me/submissions/2d6b33b2-4148-4d02-882f-b7b9a5c851f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_cc.Thm_OAI_UniversalTensorSquare_sg2105
import Theorems.hex_cd.hex_e7.Thm_OAI_UniversalTensorSquare_sg474

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2105 _root_.OAI.UniversalTensorSquare.sg474

end UniversalTensorSquare
end
end OAI
