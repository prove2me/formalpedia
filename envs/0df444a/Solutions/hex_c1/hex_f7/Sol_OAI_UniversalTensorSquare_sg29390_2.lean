-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29390
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:16.341871+00:00
-- url     : https://prove2.me/submissions/a5ef70f5-fc6d-4eb6-a60b-c2ec881fc780

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_0e.hex_84.Thm_OAI_UniversalTensorSquare_sg878
import Theorems.hex_85.hex_8c.Thm_OAI_UniversalTensorSquare_sg15544

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [3,3,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg878
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15544

end UniversalTensorSquare
end
end OAI
