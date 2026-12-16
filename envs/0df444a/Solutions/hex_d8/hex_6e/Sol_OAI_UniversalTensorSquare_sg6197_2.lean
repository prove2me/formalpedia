-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6197
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:43.87951+00:00
-- url     : https://prove2.me/submissions/6bb397d0-6dc8-4978-a085-21d6e7c9fecf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [4,4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg589 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
