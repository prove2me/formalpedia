-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24334
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:40.039184+00:00
-- url     : https://prove2.me/submissions/4b9f3c9a-aaff-473f-8e23-160466b1c2fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_1a.hex_25.Thm_OAI_UniversalTensorSquare_sg9254

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,4,3,3,3,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,4,4,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9254

end UniversalTensorSquare
end
end OAI
