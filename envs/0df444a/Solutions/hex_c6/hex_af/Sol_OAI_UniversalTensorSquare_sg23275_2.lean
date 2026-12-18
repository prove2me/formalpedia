-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23275
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.250493+00:00
-- url     : https://prove2.me/submissions/8228c454-a4bf-4db1-8aa0-2376382ef046

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4e.hex_eb.Thm_OAI_UniversalTensorSquare_sg6443
import Theorems.hex_73.hex_48.Thm_OAI_UniversalTensorSquare_sg6790

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,3,3,3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6443 _root_.OAI.UniversalTensorSquare.sg6790

end UniversalTensorSquare
end
end OAI
