-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40167
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:41.233371+00:00
-- url     : https://prove2.me/submissions/eee97e0c-511b-42ac-9d0e-b5b0dbaab143

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_12.hex_5f.Thm_OAI_UniversalTensorSquare_sg17737

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,6,5,3,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17737

end UniversalTensorSquare
end
end OAI
