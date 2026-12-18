-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:28.762789+00:00
-- url     : https://prove2.me/submissions/b75a45cc-277c-4c13-9c1c-739c32036290

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_97.hex_cd.Thm_OAI_UniversalTensorSquare_sg10428

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,6,6,5,2,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [6,5,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6900
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10428

end UniversalTensorSquare
end
end OAI
