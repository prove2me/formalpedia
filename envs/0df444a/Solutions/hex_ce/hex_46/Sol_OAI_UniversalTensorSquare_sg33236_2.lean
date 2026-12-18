-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:35.56753+00:00
-- url     : https://prove2.me/submissions/8479005e-6575-4693-a4d5-f8daae59fd40

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_3d.Thm_OAI_UniversalTensorSquare_sg18912
import Theorems.hex_38.hex_ea.Thm_OAI_UniversalTensorSquare_sg19725

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,5,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18912 _root_.OAI.UniversalTensorSquare.sg19725

end UniversalTensorSquare
end
end OAI
