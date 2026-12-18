-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30634
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:05.368241+00:00
-- url     : https://prove2.me/submissions/a22c80f8-0b44-4fef-b3d4-e0e5db60dea6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_20.hex_04.Thm_OAI_UniversalTensorSquare_sg9686

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,8,4,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [8,5,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5275
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9686

end UniversalTensorSquare
end
end OAI
