-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11736
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:43.923574+00:00
-- url     : https://prove2.me/submissions/ad467844-26e2-4880-8075-e9005520899c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5e.hex_7f.Thm_OAI_UniversalTensorSquare_sg2633
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2633 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
