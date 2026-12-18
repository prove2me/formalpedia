-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26599
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:31.602794+00:00
-- url     : https://prove2.me/submissions/5dd80d77-9dc2-4cb2-8667-862d8fe4716d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_68.hex_98.Thm_OAI_UniversalTensorSquare_sg38
import Theorems.hex_2b.hex_02.Thm_OAI_UniversalTensorSquare_sg6907

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,3,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [11,4,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5275 _root_.OAI.UniversalTensorSquare.sg38
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6907

end UniversalTensorSquare
end
end OAI
