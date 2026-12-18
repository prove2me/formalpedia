-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7853
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:38.364089+00:00
-- url     : https://prove2.me/submissions/2efcba32-f585-459f-8cd5-f889313f8585

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771
import Theorems.hex_05.hex_13.Thm_OAI_UniversalTensorSquare_sg789

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,2,2,2,2] [5,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg771 _root_.OAI.UniversalTensorSquare.sg789

end UniversalTensorSquare
end
end OAI
