-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:58.232575+00:00
-- url     : https://prove2.me/submissions/745a10d5-203a-43e8-8eaf-bd0138b89937

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,2,1] [3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg180 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
