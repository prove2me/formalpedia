-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.454328+00:00
-- url     : https://prove2.me/submissions/04f94bd3-8330-451e-8529-46530c84cc16

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bd.hex_2b.Thm_OAI_UniversalTensorSquare_sg543
import Theorems.hex_d1.hex_3f.Thm_OAI_UniversalTensorSquare_sg2372

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,6,6,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg543 _root_.OAI.UniversalTensorSquare.sg2372

end UniversalTensorSquare
end
end OAI
