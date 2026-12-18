-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24227
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:44.225579+00:00
-- url     : https://prove2.me/submissions/3bf4b2a7-218a-4b1c-89a8-47c8fb5ce842

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_b1.hex_7b.Thm_OAI_UniversalTensorSquare_sg9720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,4,3,3,3,3,3,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5261
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9720

end UniversalTensorSquare
end
end OAI
