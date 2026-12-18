-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21998
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:15.94932+00:00
-- url     : https://prove2.me/submissions/bc8a8f5c-d846-4645-9084-84319e83d925

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_09.hex_fc.Thm_OAI_UniversalTensorSquare_sg7646

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,4,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6154 _root_.OAI.UniversalTensorSquare.sg7646

end UniversalTensorSquare
end
end OAI
