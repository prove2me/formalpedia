-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:30.44574+00:00
-- url     : https://prove2.me/submissions/4111b3a9-a9be-4f71-8d2d-377a231b1303

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,4,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6735

end UniversalTensorSquare
end
end OAI
