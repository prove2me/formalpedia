-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13125
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:18.007184+00:00
-- url     : https://prove2.me/submissions/b2aa2313-bf14-4cc1-adbb-3d007c197346

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,3,1,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI
