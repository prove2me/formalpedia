-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31399
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:02.196727+00:00
-- url     : https://prove2.me/submissions/b0671dd2-ccb8-41cf-8f8e-068783a8014c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e9.hex_b0.Thm_OAI_UniversalTensorSquare_sg6891
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_8d.hex_82.Thm_OAI_UniversalTensorSquare_sg6946

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,5,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,5,3,2,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6891 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6946

end UniversalTensorSquare
end
end OAI
