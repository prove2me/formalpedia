-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7943
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.070155+00:00
-- url     : https://prove2.me/submissions/c8c16a22-7894-4c07-a7c1-f866290da88c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_a2.Thm_OAI_UniversalTensorSquare_sg280
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [7,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg280 _root_.OAI.UniversalTensorSquare.sg1639

end UniversalTensorSquare
end
end OAI
