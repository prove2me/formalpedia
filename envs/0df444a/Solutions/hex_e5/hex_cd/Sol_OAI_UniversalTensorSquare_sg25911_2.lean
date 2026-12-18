-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25911
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:36.996536+00:00
-- url     : https://prove2.me/submissions/2547d15e-210c-466f-a958-9c38df7caad6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6e.hex_4b.Thm_OAI_UniversalTensorSquare_sg2228
import Theorems.hex_03.hex_84.Thm_OAI_UniversalTensorSquare_sg15521

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2228 _root_.OAI.UniversalTensorSquare.sg15521

end UniversalTensorSquare
end
end OAI
