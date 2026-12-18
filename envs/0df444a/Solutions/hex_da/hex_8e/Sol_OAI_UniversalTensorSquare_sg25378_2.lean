-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25378
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:11.895416+00:00
-- url     : https://prove2.me/submissions/f91d6254-93be-4458-92aa-62010d330482

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_ce.hex_b6.Thm_OAI_UniversalTensorSquare_sg10327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,5,4,4,4,4,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8415 _root_.OAI.UniversalTensorSquare.sg10327

end UniversalTensorSquare
end
end OAI
