-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:26.862706+00:00
-- url     : https://prove2.me/submissions/5d6306cb-73f4-42b0-b3b7-8d76cbd36a1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_a4.hex_41.Thm_OAI_UniversalTensorSquare_sg11767

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,4,2,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6119 _root_.OAI.UniversalTensorSquare.sg11767

end UniversalTensorSquare
end
end OAI
