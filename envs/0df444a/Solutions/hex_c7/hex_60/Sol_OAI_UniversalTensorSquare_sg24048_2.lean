-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:50.992843+00:00
-- url     : https://prove2.me/submissions/34fba716-0358-4940-ba6e-5bb8303d1622

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_0f.hex_bf.Thm_OAI_UniversalTensorSquare_sg7000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,5,4,3,2,2,2] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [4,4,4,3,3,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5236 _root_.OAI.UniversalTensorSquare.sg32
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg7000

end UniversalTensorSquare
end
end OAI
