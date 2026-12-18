-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27477
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:41.510161+00:00
-- url     : https://prove2.me/submissions/0c983a3d-44bc-494a-85bf-2f78ddcff3ae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_02.hex_88.Thm_OAI_UniversalTensorSquare_sg10287

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,6,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10287

end UniversalTensorSquare
end
end OAI
