-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23461
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.734697+00:00
-- url     : https://prove2.me/submissions/a170e417-602a-4baf-9aef-e1a7873f6740

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_93.Thm_OAI_UniversalTensorSquare_sg12910
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_6f.hex_7c.Thm_OAI_UniversalTensorSquare_sg551

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,7,2,2,2,2,2,2,2,1,1] [8,6,2,2,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12910 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg551

end UniversalTensorSquare
end
end OAI
