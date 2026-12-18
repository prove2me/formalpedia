-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39928
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:55.694412+00:00
-- url     : https://prove2.me/submissions/2d658378-fb52-47b2-a015-f52af2adb16f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_41.hex_fd.Thm_OAI_UniversalTensorSquare_sg17554

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,6,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17554

end UniversalTensorSquare
end
end OAI
