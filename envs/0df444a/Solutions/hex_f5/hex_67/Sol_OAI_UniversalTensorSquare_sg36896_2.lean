-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36896
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:59.09994+00:00
-- url     : https://prove2.me/submissions/3760182c-491d-42c2-b193-34218dbc437c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_ff.hex_d1.Thm_OAI_UniversalTensorSquare_sg17426

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,6,5,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17426

end UniversalTensorSquare
end
end OAI
