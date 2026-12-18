-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:01.231224+00:00
-- url     : https://prove2.me/submissions/82049c68-fae8-455b-9e64-d749ef3a79ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_08.Thm_OAI_UniversalTensorSquare_sg8489
import Theorems.hex_63.hex_02.Thm_OAI_UniversalTensorSquare_sg10219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8489 _root_.OAI.UniversalTensorSquare.sg10219

end UniversalTensorSquare
end
end OAI
