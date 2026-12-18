-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25710
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:37.303952+00:00
-- url     : https://prove2.me/submissions/97a16e06-1af1-4188-95eb-80ed361c3745

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_a3.hex_75.Thm_OAI_UniversalTensorSquare_sg10410

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,4,4,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10410

end UniversalTensorSquare
end
end OAI
