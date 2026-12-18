-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20591
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:19.883492+00:00
-- url     : https://prove2.me/submissions/8fdbb73e-07e8-42a8-b05a-f9ded184e802

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_8a.hex_6f.Thm_OAI_UniversalTensorSquare_sg236
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,4,3,2,2,2,1,1] [9,9,4,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6151

end UniversalTensorSquare
end
end OAI
