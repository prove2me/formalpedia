-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:10.251526+00:00
-- url     : https://prove2.me/submissions/321aeec9-e995-462d-b77a-2a6ca1596a0e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_94.hex_87.Thm_OAI_UniversalTensorSquare_sg17844

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,6,6,4,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20509 _root_.OAI.UniversalTensorSquare.sg17844

end UniversalTensorSquare
end
end OAI
