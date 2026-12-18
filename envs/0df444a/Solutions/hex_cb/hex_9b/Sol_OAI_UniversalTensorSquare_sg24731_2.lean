-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24731
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:58.342931+00:00
-- url     : https://prove2.me/submissions/2cab36e5-4a6b-4625-9d18-a99a2a77528c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_0f.Thm_OAI_UniversalTensorSquare_sg8484
import Theorems.hex_ce.hex_b6.Thm_OAI_UniversalTensorSquare_sg10327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,6,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8484 _root_.OAI.UniversalTensorSquare.sg10327

end UniversalTensorSquare
end
end OAI
