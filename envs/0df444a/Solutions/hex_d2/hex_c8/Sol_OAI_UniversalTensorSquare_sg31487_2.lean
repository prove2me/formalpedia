-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31487
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:17.514225+00:00
-- url     : https://prove2.me/submissions/8abb2c0e-bf2c-4eb3-9b50-38bf6b3eff88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_be.hex_d8.Thm_OAI_UniversalTensorSquare_sg9702

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,7,5,5,5,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [7,3,3,3,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9702

end UniversalTensorSquare
end
end OAI
