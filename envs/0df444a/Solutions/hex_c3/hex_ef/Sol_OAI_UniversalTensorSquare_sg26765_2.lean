-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26765
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:27.501178+00:00
-- url     : https://prove2.me/submissions/de823c20-4557-4974-b108-5f6df045e4e6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_6d.hex_bc.Thm_OAI_UniversalTensorSquare_sg10272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,7,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10272

end UniversalTensorSquare
end
end OAI
