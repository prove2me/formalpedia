-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:12.935733+00:00
-- url     : https://prove2.me/submissions/dea22090-54e8-4ddb-833a-23b33402e6eb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_3e.Thm_OAI_UniversalTensorSquare_sg1500
import Theorems.hex_bd.hex_2b.Thm_OAI_UniversalTensorSquare_sg543

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1500 _root_.OAI.UniversalTensorSquare.sg543

end UniversalTensorSquare
end
end OAI
