-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23533
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:59.738121+00:00
-- url     : https://prove2.me/submissions/7d8a6562-f05b-437c-a730-bb70ca96d9ad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_62.Thm_OAI_UniversalTensorSquare_sg7809
import Theorems.hex_39.hex_2b.Thm_OAI_UniversalTensorSquare_sg8210

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [6,5,5,5,5,5,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7809 _root_.OAI.UniversalTensorSquare.sg8210

end UniversalTensorSquare
end
end OAI
