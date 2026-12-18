-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25421
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:11.532398+00:00
-- url     : https://prove2.me/submissions/4bc583b6-303b-4ded-a562-982a793336ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_af.hex_b6.Thm_OAI_UniversalTensorSquare_sg10247

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,5,5,5,5,4,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10247

end UniversalTensorSquare
end
end OAI
