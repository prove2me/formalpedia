-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8715
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.277648+00:00
-- url     : https://prove2.me/submissions/8d63060f-4136-4170-91b1-be8a56ecc627

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_c4.Thm_OAI_UniversalTensorSquare_sg903
import Theorems.hex_87.hex_27.Thm_OAI_UniversalTensorSquare_sg1328

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1] [6,5,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg903 _root_.OAI.UniversalTensorSquare.sg1328

end UniversalTensorSquare
end
end OAI
