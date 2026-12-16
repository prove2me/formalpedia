-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg73
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:14.945808+00:00
-- url     : https://prove2.me/submissions/96e0d58f-ecd5-4dce-8763-767ee85e5a8f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1] [4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg36

end UniversalTensorSquare
end
end OAI
