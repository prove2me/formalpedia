-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23253
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.433727+00:00
-- url     : https://prove2.me/submissions/9b14e978-9d75-409b-9e38-8c1eeb0363aa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_93.Thm_OAI_UniversalTensorSquare_sg12910
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,3,2,2,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,7,2,2,2,2,2,2,2,1,1] [8,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12910 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg548

end UniversalTensorSquare
end
end OAI
