-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18274
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:38.502048+00:00
-- url     : https://prove2.me/submissions/b1e9e702-8e27-4264-bc5d-e017eeee1b03

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_df.hex_13.Thm_OAI_UniversalTensorSquare_sg10867

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,2,2,2,2,1,1] [10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [5,4] (by decide)) _root_.OAI.UniversalTensorSquare.sg10867

end UniversalTensorSquare
end
end OAI
