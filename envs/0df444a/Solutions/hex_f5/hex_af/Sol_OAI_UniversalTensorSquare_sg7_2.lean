-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:56.283625+00:00
-- url     : https://prove2.me/submissions/28b64020-af9b-4be1-8a48-0c63967bebcb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3] [3] :=
  (rowSquare_trivial [3] (by decide))

end UniversalTensorSquare
end
end OAI
