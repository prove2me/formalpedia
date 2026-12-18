-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7711
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.140675+00:00
-- url     : https://prove2.me/submissions/15840e70-a428-4760-8f3d-d04bf13dfe12

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Theorems.hex_e6.hex_41.Thm_OAI_UniversalTensorSquare_sg1023

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg889 _root_.OAI.UniversalTensorSquare.sg1023

end UniversalTensorSquare
end
end OAI
