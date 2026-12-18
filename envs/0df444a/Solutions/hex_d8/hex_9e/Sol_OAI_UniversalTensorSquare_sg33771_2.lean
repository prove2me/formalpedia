-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33771
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:24.490318+00:00
-- url     : https://prove2.me/submissions/ae54af03-6792-4960-8aea-6e6b5de7feb7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_e7.hex_48.Thm_OAI_UniversalTensorSquare_sg17201

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,8,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17201

end UniversalTensorSquare
end
end OAI
