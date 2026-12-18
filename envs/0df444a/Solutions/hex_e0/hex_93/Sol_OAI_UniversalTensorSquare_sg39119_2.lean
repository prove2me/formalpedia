-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:41.141278+00:00
-- url     : https://prove2.me/submissions/45a5b051-8e2e-4c2d-96eb-e200abd5f274

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_18.hex_e9.Thm_OAI_UniversalTensorSquare_sg18070

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,6,6,5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18070

end UniversalTensorSquare
end
end OAI
