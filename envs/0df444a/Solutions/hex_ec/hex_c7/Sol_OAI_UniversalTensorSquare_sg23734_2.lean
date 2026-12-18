-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23734
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:18.176296+00:00
-- url     : https://prove2.me/submissions/1bae5ba9-a037-4e3a-b224-c0f5669cf66e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_c6.Thm_OAI_UniversalTensorSquare_sg8345
import Theorems.hex_32.hex_94.Thm_OAI_UniversalTensorSquare_sg10615

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,5,4,4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8345 _root_.OAI.UniversalTensorSquare.sg10615

end UniversalTensorSquare
end
end OAI
