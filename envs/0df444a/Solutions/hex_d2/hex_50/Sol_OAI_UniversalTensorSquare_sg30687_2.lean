-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30687
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:27.687862+00:00
-- url     : https://prove2.me/submissions/119be3db-89f9-4a53-a09a-e8e403c00e03

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_98.hex_68.Thm_OAI_UniversalTensorSquare_sg8441
import Theorems.hex_14.hex_7b.Thm_OAI_UniversalTensorSquare_sg10334

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,8,6,4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8441 _root_.OAI.UniversalTensorSquare.sg10334

end UniversalTensorSquare
end
end OAI
