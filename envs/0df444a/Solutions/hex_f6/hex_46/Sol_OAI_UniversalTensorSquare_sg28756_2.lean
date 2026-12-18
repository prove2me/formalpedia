-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28756
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:16.623032+00:00
-- url     : https://prove2.me/submissions/44b7da59-c706-48fb-a37e-bbf72b546740

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_39.Thm_OAI_UniversalTensorSquare_sg217
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_ec.hex_2a.Thm_OAI_UniversalTensorSquare_sg12931

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,1,1,1,1,1,1,1,1] [17] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg217 _root_.OAI.UniversalTensorSquare.sg718
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12931

end UniversalTensorSquare
end
end OAI
