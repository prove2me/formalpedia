-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg113
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:18.319581+00:00
-- url     : https://prove2.me/submissions/0df7d643-38b8-49a5-9619-aa0d5d591fee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1,1,1] [7] :=
  (rowSquare_trivial [2,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
