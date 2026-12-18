-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24395
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:25.310773+00:00
-- url     : https://prove2.me/submissions/bea8729e-47bd-4178-a004-0ab699aec654

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_e0.Thm_OAI_UniversalTensorSquare_sg8550
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,6,5,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8550 _root_.OAI.UniversalTensorSquare.sg10100

end UniversalTensorSquare
end
end OAI
