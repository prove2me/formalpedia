-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:53.919345+00:00
-- url     : https://prove2.me/submissions/bf81f170-5ad9-422a-92e4-4adc9cdf3488

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b3.hex_47.Thm_OAI_UniversalTensorSquare_sg4637
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_d8.hex_6e.Thm_OAI_UniversalTensorSquare_sg6197

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,3,3,3,3,3,3] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [5,5,5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4637 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6197

end UniversalTensorSquare
end
end OAI
