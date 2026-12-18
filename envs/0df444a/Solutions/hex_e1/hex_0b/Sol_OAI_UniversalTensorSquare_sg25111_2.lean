-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25111
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:39.712054+00:00
-- url     : https://prove2.me/submissions/5446e15b-1c20-4109-a164-91accbbc932d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_4a.hex_86.Thm_OAI_UniversalTensorSquare_sg9882

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,3,3,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5261
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9882

end UniversalTensorSquare
end
end OAI
