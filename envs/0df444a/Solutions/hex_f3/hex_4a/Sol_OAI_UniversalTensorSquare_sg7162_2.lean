-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7162
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:15.268635+00:00
-- url     : https://prove2.me/submissions/6dd2fe05-2b9a-40e7-afdc-ab2b21002e8e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_4b.Thm_OAI_UniversalTensorSquare_sg931
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,6,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg931 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
