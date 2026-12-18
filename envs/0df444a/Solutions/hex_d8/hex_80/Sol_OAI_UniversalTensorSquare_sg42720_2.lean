-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42720
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:21.39676+00:00
-- url     : https://prove2.me/submissions/e844563d-eeb5-4954-9e73-bf3a89c245ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_fc.hex_8a.Thm_OAI_UniversalTensorSquare_sg17839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,6,5,5,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17839

end UniversalTensorSquare
end
end OAI
