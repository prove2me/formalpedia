-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27549
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:43.360771+00:00
-- url     : https://prove2.me/submissions/e4a068e8-0da4-4c16-a75a-bd3187356f2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_86.hex_d2.Thm_OAI_UniversalTensorSquare_sg9132

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,4,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8861 _root_.OAI.UniversalTensorSquare.sg9132

end UniversalTensorSquare
end
end OAI
