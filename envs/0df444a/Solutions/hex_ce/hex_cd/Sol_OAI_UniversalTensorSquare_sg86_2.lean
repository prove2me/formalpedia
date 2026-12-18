-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.108066+00:00
-- url     : https://prove2.me/submissions/c3a1bfcd-a6c4-47c7-857f-d73b8ba90d45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3] [6] :=
  (rowSquare_trivial [3,3] (by decide))

end UniversalTensorSquare
end
end OAI
