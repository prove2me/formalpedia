-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3337
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:58.06861+00:00
-- url     : https://prove2.me/submissions/0ed5248f-f1ff-4a8a-92b8-c94101752d37

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c2.hex_4c.Thm_OAI_UniversalTensorSquare_sg759
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,3,2,1] [3,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg759 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
