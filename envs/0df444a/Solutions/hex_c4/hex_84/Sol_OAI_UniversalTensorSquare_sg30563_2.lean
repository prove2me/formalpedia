-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30563
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:09.240569+00:00
-- url     : https://prove2.me/submissions/dfe0f4d6-0b4f-44c2-b336-e659ba98412d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_e1.hex_ec.Thm_OAI_UniversalTensorSquare_sg10336

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,5,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10336

end UniversalTensorSquare
end
end OAI
