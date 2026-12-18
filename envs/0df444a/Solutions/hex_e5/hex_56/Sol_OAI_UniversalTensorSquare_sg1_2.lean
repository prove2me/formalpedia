-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:55.33848+00:00
-- url     : https://prove2.me/submissions/b5e083f7-528f-454f-9dad-46db7bcf2915

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [1,1] [2] :=
  (rowSquare_trivial [1,1] (by decide))

end UniversalTensorSquare
end
end OAI
