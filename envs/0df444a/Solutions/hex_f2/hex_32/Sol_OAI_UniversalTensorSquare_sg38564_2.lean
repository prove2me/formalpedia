-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38564
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:56.326612+00:00
-- url     : https://prove2.me/submissions/59e4365d-ff8f-4d35-a331-f85c93113e0f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_b5.Thm_OAI_UniversalTensorSquare_sg18916
import Theorems.hex_ed.hex_82.Thm_OAI_UniversalTensorSquare_sg19867

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,3,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18916 _root_.OAI.UniversalTensorSquare.sg19867

end UniversalTensorSquare
end
end OAI
