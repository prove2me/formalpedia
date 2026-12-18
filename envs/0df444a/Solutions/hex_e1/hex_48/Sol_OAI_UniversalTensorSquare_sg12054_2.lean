-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12054
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:17.256772+00:00
-- url     : https://prove2.me/submissions/b85cd860-e5ae-413f-9684-04b9ccd90df6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_63.hex_ca.Thm_OAI_UniversalTensorSquare_sg7269

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,1] [2,1,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg7269

end UniversalTensorSquare
end
end OAI
