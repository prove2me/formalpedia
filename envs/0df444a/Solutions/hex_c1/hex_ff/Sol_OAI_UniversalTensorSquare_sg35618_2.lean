-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35618
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:30.402943+00:00
-- url     : https://prove2.me/submissions/4bdc073a-7867-4df2-85df-598f78f2379a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_01.hex_78.Thm_OAI_UniversalTensorSquare_sg20749
import Theorems.hex_02.hex_57.Thm_OAI_UniversalTensorSquare_sg16278

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,7,7,6,5,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20749 _root_.OAI.UniversalTensorSquare.sg16278

end UniversalTensorSquare
end
end OAI
