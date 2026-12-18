-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:38.448643+00:00
-- url     : https://prove2.me/submissions/a06a8dbe-d07d-440b-be0c-bc97df67b593

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_df.hex_13.Thm_OAI_UniversalTensorSquare_sg10867

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,2,2,2,2,1,1] [4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [5,4] [3,3,3] 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg10867

end UniversalTensorSquare
end
end OAI
