-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:12.535206+00:00
-- url     : https://prove2.me/submissions/41ac8f1c-52db-4407-b970-c00f099bbd3b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2] [3,2] :=
  (@rowSquare_short [3,2] [3,2] 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end UniversalTensorSquare
end
end OAI
