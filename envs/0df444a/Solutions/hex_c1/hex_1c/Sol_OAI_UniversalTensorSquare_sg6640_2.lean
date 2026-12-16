-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:32.705141+00:00
-- url     : https://prove2.me/submissions/85c0bad4-27df-4228-ade9-796cb4cf8103

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_9f.Thm_OAI_UniversalTensorSquare_sg942
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [4,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg942 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
