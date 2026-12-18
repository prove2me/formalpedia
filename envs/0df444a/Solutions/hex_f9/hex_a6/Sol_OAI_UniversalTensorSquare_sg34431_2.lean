-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34431
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:15.292568+00:00
-- url     : https://prove2.me/submissions/7250e5f4-744a-46a7-98c2-6ee728cdf3e4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_80.hex_0e.Thm_OAI_UniversalTensorSquare_sg17310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,8,4,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17310

end UniversalTensorSquare
end
end OAI
