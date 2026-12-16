-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5500
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:53.741554+00:00
-- url     : https://prove2.me/submissions/d702a845-3cb2-4502-af94-bf09f486a599

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151
import Theorems.hex_34.hex_50.Thm_OAI_UniversalTensorSquare_sg1499

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1] [7,5,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg151 _root_.OAI.UniversalTensorSquare.sg1499

end UniversalTensorSquare
end
end OAI
