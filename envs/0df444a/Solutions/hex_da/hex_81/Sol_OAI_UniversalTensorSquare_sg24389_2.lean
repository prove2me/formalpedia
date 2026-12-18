-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24389
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:25.04276+00:00
-- url     : https://prove2.me/submissions/fed2ae0a-81db-4fa1-8f62-dbbaa2a37d82

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_b3.hex_0b.Thm_OAI_UniversalTensorSquare_sg10226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,6,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10226

end UniversalTensorSquare
end
end OAI
