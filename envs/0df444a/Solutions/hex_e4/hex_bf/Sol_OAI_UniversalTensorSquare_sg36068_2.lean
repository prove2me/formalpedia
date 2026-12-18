-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36068
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:22.085758+00:00
-- url     : https://prove2.me/submissions/b95a4b80-bdde-4f95-a79e-8274cb1d23e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620
import Theorems.hex_7b.hex_9f.Thm_OAI_UniversalTensorSquare_sg11625

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,7,6,4,3,3,1,1,1,1] := by
  have h12 : RowSquare [11,9,4,3,2,2,1,1,1,1,1,1,1] [6,5,5,5,4,4,3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg165 _root_.OAI.UniversalTensorSquare.sg19620
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11625

end UniversalTensorSquare
end
end OAI
