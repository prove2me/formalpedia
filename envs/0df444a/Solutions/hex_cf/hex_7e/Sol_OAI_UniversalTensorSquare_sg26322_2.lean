-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26322
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:49.738016+00:00
-- url     : https://prove2.me/submissions/fe562664-467d-400a-b5a8-e248be7c19fa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_a6.hex_b7.Thm_OAI_UniversalTensorSquare_sg6944

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,3,3,2,2,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6944

end UniversalTensorSquare
end
end OAI
