-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7240
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:33.210487+00:00
-- url     : https://prove2.me/submissions/6dba04a7-9442-4310-9711-ee1f0854080a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1] [4,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg838 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
