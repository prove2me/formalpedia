-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:10.333277+00:00
-- url     : https://prove2.me/submissions/c3326ec6-11e3-43eb-a557-ca3afd552be1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_3d.hex_1b.Thm_OAI_UniversalTensorSquare_sg10224

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,5,4,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10224

end UniversalTensorSquare
end
end OAI
