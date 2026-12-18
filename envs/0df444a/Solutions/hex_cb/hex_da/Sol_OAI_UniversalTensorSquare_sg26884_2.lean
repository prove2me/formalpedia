-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26884
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:38.57149+00:00
-- url     : https://prove2.me/submissions/12f7d1d0-35fc-4553-bd3c-11513ba82921

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_ef.hex_a4.Thm_OAI_UniversalTensorSquare_sg10264

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,5,4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10264

end UniversalTensorSquare
end
end OAI
