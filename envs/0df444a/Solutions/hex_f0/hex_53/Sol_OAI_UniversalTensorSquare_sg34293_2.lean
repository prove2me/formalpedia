-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34293
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:01.817182+00:00
-- url     : https://prove2.me/submissions/e16122d3-9199-4b8e-8a09-23a92a2aa15a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_3a.hex_fe.Thm_OAI_UniversalTensorSquare_sg17343

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,4,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17343

end UniversalTensorSquare
end
end OAI
