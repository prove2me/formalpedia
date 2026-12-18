-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36063
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:21.639744+00:00
-- url     : https://prove2.me/submissions/4b7413bb-3d8d-49e2-9b1a-c5ff476adc4b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_9c.hex_64.Thm_OAI_UniversalTensorSquare_sg17509

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,7,6,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17509

end UniversalTensorSquare
end
end OAI
