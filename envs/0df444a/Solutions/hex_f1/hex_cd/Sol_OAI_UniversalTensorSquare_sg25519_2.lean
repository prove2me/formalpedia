-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25519
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.078273+00:00
-- url     : https://prove2.me/submissions/53980664-7e48-4aa5-9310-f8a1c5be0dcf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_30.hex_d9.Thm_OAI_UniversalTensorSquare_sg8117

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,5,5,5,4,2,2] := by
  have h12 : RowSquare [8,6,1,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg8861
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8117

end UniversalTensorSquare
end
end OAI
