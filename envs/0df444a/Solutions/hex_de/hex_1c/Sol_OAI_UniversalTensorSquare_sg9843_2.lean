-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9843
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:31.456713+00:00
-- url     : https://prove2.me/submissions/f4af3ee8-7e64-482b-a343-e88ffa5aa836

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_83.Thm_OAI_UniversalTensorSquare_sg1379
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,5,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1379 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
