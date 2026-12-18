-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:58.431209+00:00
-- url     : https://prove2.me/submissions/7a4def7b-05ba-47b6-852b-5c43e2c4d24c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1330 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
