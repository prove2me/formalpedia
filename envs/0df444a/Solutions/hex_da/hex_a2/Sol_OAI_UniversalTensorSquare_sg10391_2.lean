-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10391
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:37.367096+00:00
-- url     : https://prove2.me/submissions/b42ccd93-0807-499f-af93-c44ed20eaf24

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1334 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
