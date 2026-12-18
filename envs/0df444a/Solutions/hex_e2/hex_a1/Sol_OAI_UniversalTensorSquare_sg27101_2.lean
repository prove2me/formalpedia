-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27101
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:17.994238+00:00
-- url     : https://prove2.me/submissions/7378dabb-6d3c-4f6a-8cd2-f887fdb61ea1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_a6.Thm_OAI_UniversalTensorSquare_sg961
import Theorems.hex_75.hex_9b.Thm_OAI_UniversalTensorSquare_sg21134

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,4,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg961 _root_.OAI.UniversalTensorSquare.sg21134

end UniversalTensorSquare
end
end OAI
