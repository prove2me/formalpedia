-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10327
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:16.641681+00:00
-- url     : https://prove2.me/submissions/8a74207e-b08a-4897-84ed-20d9c27470c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_1f.hex_d0.Thm_OAI_UniversalTensorSquare_sg6922

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6922

end UniversalTensorSquare
end
end OAI
