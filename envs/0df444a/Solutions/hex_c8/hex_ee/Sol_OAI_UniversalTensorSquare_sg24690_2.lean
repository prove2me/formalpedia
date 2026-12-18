-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24690
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:16.72224+00:00
-- url     : https://prove2.me/submissions/34933e9d-990e-4ba6-8e1e-5dcf6dc0fda4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748
import Theorems.hex_b1.hex_3a.Thm_OAI_UniversalTensorSquare_sg9694

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,4,4,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [8,3,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg4748
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9694

end UniversalTensorSquare
end
end OAI
