-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4930
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:56.770492+00:00
-- url     : https://prove2.me/submissions/c3e3a454-0e4a-46bb-a0a3-99698eb43feb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_53.Thm_OAI_UniversalTensorSquare_sg426
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg426 _root_.OAI.UniversalTensorSquare.sg427

end UniversalTensorSquare
end
end OAI
