-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40136
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:13.509794+00:00
-- url     : https://prove2.me/submissions/a04ea182-c9a7-436a-9726-4310672bb8f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_d1.hex_15.Thm_OAI_UniversalTensorSquare_sg20149

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,5,5,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18911 _root_.OAI.UniversalTensorSquare.sg20149

end UniversalTensorSquare
end
end OAI
