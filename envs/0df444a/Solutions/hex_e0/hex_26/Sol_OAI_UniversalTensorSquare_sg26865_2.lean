-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26865
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:23.976257+00:00
-- url     : https://prove2.me/submissions/c7fa203b-038b-4921-8546-44276bb478ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_41.hex_01.Thm_OAI_UniversalTensorSquare_sg6394
import Theorems.hex_f4.hex_a4.Thm_OAI_UniversalTensorSquare_sg5856

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,5,3,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [8,3,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg6394
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5856

end UniversalTensorSquare
end
end OAI
