-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29875
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:39.765012+00:00
-- url     : https://prove2.me/submissions/02a8a023-21dd-4ae3-8aa8-6858e09f01c4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_91.hex_fa.Thm_OAI_UniversalTensorSquare_sg10280

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,5,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10280

end UniversalTensorSquare
end
end OAI
