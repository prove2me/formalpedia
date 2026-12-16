-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2548
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:08.166436+00:00
-- url     : https://prove2.me/submissions/bdc9a1b6-5de9-4c80-908d-e893ecd08a9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI
