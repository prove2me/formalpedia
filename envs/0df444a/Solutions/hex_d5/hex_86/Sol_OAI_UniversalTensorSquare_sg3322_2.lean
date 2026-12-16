-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3322
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.950724+00:00
-- url     : https://prove2.me/submissions/f66dbc78-16ca-43a8-8c98-098e548fbcbc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_36.Thm_OAI_UniversalTensorSquare_sg442
import Theorems.hex_21.hex_85.Thm_OAI_UniversalTensorSquare_sg96

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg442 _root_.OAI.UniversalTensorSquare.sg96

end UniversalTensorSquare
end
end OAI
