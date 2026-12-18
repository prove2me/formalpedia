-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.808972+00:00
-- url     : https://prove2.me/submissions/76d3c21f-1e0d-4f5a-98ac-519fa099f7c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_1b.hex_93.Thm_OAI_UniversalTensorSquare_sg12910
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,2,2,2,2,2,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,4,3,2,2,2,2,2,1,1] [8,6,2,2,2,2,2,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg12910
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI
