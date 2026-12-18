-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7780
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:19.569414+00:00
-- url     : https://prove2.me/submissions/5bc2803f-d37b-4f4b-9275-a92e61a95a47

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_82.hex_af.Thm_OAI_UniversalTensorSquare_sg313

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1754 _root_.OAI.UniversalTensorSquare.sg313

end UniversalTensorSquare
end
end OAI
