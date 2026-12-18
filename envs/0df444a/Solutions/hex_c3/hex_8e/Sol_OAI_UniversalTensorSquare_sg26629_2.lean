-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26629
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.722428+00:00
-- url     : https://prove2.me/submissions/1e1c81d6-4298-4a3e-8314-6f8a3043b00b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,4,3,3,2,2,1] := by
  have h12 : RowSquare [8,6,2,1,1,1,1,1,1,1,1,1] [7,6,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6735 _root_.OAI.UniversalTensorSquare.sg42
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5236

end UniversalTensorSquare
end
end OAI
