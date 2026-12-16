-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2806
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:13.088975+00:00
-- url     : https://prove2.me/submissions/31731156-4a0a-46db-a591-90893d9c00a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_21.hex_9f.Thm_OAI_UniversalTensorSquare_sg942

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,2,1] [3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg942

end UniversalTensorSquare
end
end OAI
