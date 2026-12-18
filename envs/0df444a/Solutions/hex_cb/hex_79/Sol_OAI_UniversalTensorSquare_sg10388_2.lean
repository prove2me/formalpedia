-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10388
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:34.222485+00:00
-- url     : https://prove2.me/submissions/d2c90f2e-af3b-4eb2-a868-018b435e6afe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334
import Theorems.hex_50.hex_3b.Thm_OAI_UniversalTensorSquare_sg1348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1334 _root_.OAI.UniversalTensorSquare.sg1348

end UniversalTensorSquare
end
end OAI
