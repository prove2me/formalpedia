-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24508
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:04.348515+00:00
-- url     : https://prove2.me/submissions/066fb005-3d03-4984-a1f0-d9a385708ed0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_1e.hex_ab.Thm_OAI_UniversalTensorSquare_sg9753

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,3,3,3,3,3,3,3,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5261
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9753

end UniversalTensorSquare
end
end OAI
