-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24497
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:19.511191+00:00
-- url     : https://prove2.me/submissions/02d4627e-a700-4f65-8fdc-ed1e4f5a5f74

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240
import Theorems.hex_0b.hex_fa.Thm_OAI_UniversalTensorSquare_sg9873

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,4,4,4,4,3,3,2,2,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,4,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7240
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9873

end UniversalTensorSquare
end
end OAI
