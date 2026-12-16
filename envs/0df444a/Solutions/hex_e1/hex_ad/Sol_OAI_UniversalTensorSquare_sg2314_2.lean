-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2314
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:06.87005+00:00
-- url     : https://prove2.me/submissions/ff8e6276-ee56-4f84-be4f-de7a0099b6b2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1] [3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
