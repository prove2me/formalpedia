-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:37.49572+00:00
-- url     : https://prove2.me/submissions/ccd49348-1293-44d4-8177-ff81ffed9417

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_96.hex_fc.Thm_OAI_UniversalTensorSquare_sg1498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,1,1,1,1,1,1,1] [8,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg1498

end UniversalTensorSquare
end
end OAI
