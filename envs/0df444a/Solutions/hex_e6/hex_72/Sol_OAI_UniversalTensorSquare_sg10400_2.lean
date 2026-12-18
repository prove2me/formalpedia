-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10400
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:42.754692+00:00
-- url     : https://prove2.me/submissions/1edb1891-e639-403b-8ad1-7e41f87a57ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_42.Thm_OAI_UniversalTensorSquare_sg1336
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,4,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1336 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
