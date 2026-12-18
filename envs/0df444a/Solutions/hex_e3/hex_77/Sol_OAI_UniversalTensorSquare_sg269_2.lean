-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg269
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:27.949204+00:00
-- url     : https://prove2.me/submissions/0a95350d-f682-4a81-a005-62368b23378b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1,1,1] [8] :=
  (rowSquare_trivial [3,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
