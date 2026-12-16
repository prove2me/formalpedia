-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:21.230484+00:00
-- url     : https://prove2.me/submissions/7a7ad32f-063d-4327-95c4-636a3926ff3b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c2.hex_4c.Thm_OAI_UniversalTensorSquare_sg759
import Theorems.hex_53.hex_0c.Thm_OAI_UniversalTensorSquare_sg68

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,3,3,1] [4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg759 _root_.OAI.UniversalTensorSquare.sg68

end UniversalTensorSquare
end
end OAI
