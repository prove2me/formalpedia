-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7650
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.872529+00:00
-- url     : https://prove2.me/submissions/a8173e1b-3a20-42c9-97c6-c784ff138b22

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg588 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
