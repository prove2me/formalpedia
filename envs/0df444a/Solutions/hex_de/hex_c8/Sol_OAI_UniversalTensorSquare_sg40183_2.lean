-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40183
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:41.230478+00:00
-- url     : https://prove2.me/submissions/86f3b4bd-aa21-4e10-82ad-0ff3a97dc523

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_be.hex_97.Thm_OAI_UniversalTensorSquare_sg18081

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,6,6,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18081

end UniversalTensorSquare
end
end OAI
