-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26619
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:01.595766+00:00
-- url     : https://prove2.me/submissions/92329147-b0a3-48d5-96ed-7a13aed3e17f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_9d.hex_a0.Thm_OAI_UniversalTensorSquare_sg10294

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,4,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [7,3,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5129 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10294

end UniversalTensorSquare
end
end OAI
