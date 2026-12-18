-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21474
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:08.376487+00:00
-- url     : https://prove2.me/submissions/2ce83ff3-7572-42d9-b556-667c7118eade

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_9a.hex_73.Thm_OAI_UniversalTensorSquare_sg2058

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [10,4,3,3,3,3,3,3,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [7,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg6119
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2058

end UniversalTensorSquare
end
end OAI
