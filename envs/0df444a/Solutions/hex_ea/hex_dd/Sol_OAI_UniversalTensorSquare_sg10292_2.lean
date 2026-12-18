-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10292
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:45.828052+00:00
-- url     : https://prove2.me/submissions/5207b61c-9f06-45e4-9fe8-46784ae8f871

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1334 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
