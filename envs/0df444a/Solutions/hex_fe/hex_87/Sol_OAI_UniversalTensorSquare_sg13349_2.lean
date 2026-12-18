-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13349
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.246548+00:00
-- url     : https://prove2.me/submissions/dbbb69f3-c339-4d4c-beb1-9d28896fa9d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_cd.Thm_OAI_UniversalTensorSquare_sg86
import Theorems.hex_52.hex_b7.Thm_OAI_UniversalTensorSquare_sg6868

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,8,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg86 _root_.OAI.UniversalTensorSquare.sg6868

end UniversalTensorSquare
end
end OAI
