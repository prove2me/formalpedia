-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31470
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:19.794353+00:00
-- url     : https://prove2.me/submissions/2f03be44-2f34-473e-ae18-df3900a6bead

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_bf.hex_4b.Thm_OAI_UniversalTensorSquare_sg10298

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,6,6,6,5,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10298

end UniversalTensorSquare
end
end OAI
