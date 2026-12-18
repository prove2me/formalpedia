-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25741
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:54.563061+00:00
-- url     : https://prove2.me/submissions/f930fc48-36b8-48a2-aa43-a4e7eda51e08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_1b.Thm_OAI_UniversalTensorSquare_sg8564
import Theorems.hex_b1.hex_01.Thm_OAI_UniversalTensorSquare_sg10090

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,5,5,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8564 _root_.OAI.UniversalTensorSquare.sg10090

end UniversalTensorSquare
end
end OAI
