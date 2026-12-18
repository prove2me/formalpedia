-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:10.723124+00:00
-- url     : https://prove2.me/submissions/9e2cb448-539f-4f5d-97f3-684763e88d6b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765
import Theorems.hex_46.hex_0a.Thm_OAI_UniversalTensorSquare_sg12575

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,8,6,6,5,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,6,4,4,4,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg765
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12575

end UniversalTensorSquare
end
end OAI
