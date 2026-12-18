-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:10.257556+00:00
-- url     : https://prove2.me/submissions/08ede58a-e28e-4b6f-920f-a0cd3fdaa179

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_7b.hex_15.Thm_OAI_UniversalTensorSquare_sg18078

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,6,6,6,6,6,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18078

end UniversalTensorSquare
end
end OAI
