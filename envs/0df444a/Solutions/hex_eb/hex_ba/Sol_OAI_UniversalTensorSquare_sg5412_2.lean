-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5412
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:53.58949+00:00
-- url     : https://prove2.me/submissions/507d9a8f-030d-42ad-9da2-1aa51deeaf32

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_3f.Thm_OAI_UniversalTensorSquare_sg383
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,1,1,1,1,1,1,1,1,1] [6,6,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg383 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
