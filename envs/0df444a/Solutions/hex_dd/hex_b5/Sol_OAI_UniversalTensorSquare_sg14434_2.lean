-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14434
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.043023+00:00
-- url     : https://prove2.me/submissions/bc777f67-9ca3-4888-8225-88e0734c2e8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_72.Thm_OAI_UniversalTensorSquare_sg4958
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1,1,1,1] [6,6,5,5,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4958 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
