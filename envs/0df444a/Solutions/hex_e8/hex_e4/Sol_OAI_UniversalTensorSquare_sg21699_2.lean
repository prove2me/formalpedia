-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21699
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:19.148024+00:00
-- url     : https://prove2.me/submissions/6b66a15a-9aab-49ea-a074-80d15ddd273b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_cd.hex_76.Thm_OAI_UniversalTensorSquare_sg3912
import Theorems.hex_33.hex_45.Thm_OAI_UniversalTensorSquare_sg6824

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,5,4,4,4,3,3,2] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [4,4,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg3912
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6824

end UniversalTensorSquare
end
end OAI
