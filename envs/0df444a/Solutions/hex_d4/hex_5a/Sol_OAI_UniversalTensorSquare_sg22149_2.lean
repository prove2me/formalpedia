-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:46.339282+00:00
-- url     : https://prove2.me/submissions/24b38c96-dfcf-4e18-a71b-ca811bb40acb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410
import Theorems.hex_2a.hex_3b.Thm_OAI_UniversalTensorSquare_sg6834

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,6,5,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6410 _root_.OAI.UniversalTensorSquare.sg6834

end UniversalTensorSquare
end
end OAI
