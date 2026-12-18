-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:18.333363+00:00
-- url     : https://prove2.me/submissions/c184a7b1-6e35-42a6-93d9-7c1dc69cf848

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_a6.Thm_OAI_UniversalTensorSquare_sg961
import Theorems.hex_da.hex_15.Thm_OAI_UniversalTensorSquare_sg21135

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,4,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg961 _root_.OAI.UniversalTensorSquare.sg21135

end UniversalTensorSquare
end
end OAI
