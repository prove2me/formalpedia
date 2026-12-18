-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11252
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.942085+00:00
-- url     : https://prove2.me/submissions/0758bd9f-c9e6-4a8e-92d1-40e140e08762

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0f.hex_8d.Thm_OAI_UniversalTensorSquare_sg2296
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2296 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
