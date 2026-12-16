-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2260
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:38.846483+00:00
-- url     : https://prove2.me/submissions/0026334c-52a9-48a8-91f3-a6b87e8246fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_85.hex_74.Thm_OAI_UniversalTensorSquare_sg1753

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,1,1,1,1,1,1] [3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1753

end UniversalTensorSquare
end
end OAI
