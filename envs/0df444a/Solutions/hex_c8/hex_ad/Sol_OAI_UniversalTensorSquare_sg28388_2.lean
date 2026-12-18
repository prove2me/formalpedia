-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28388
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:37.210018+00:00
-- url     : https://prove2.me/submissions/71cda740-01ac-47e9-9278-a392d6ced157

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_21.hex_1a.Thm_OAI_UniversalTensorSquare_sg6004
import Theorems.hex_17.hex_76.Thm_OAI_UniversalTensorSquare_sg11499

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,5,5,5,3,3,3,3,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1] [6,5,5,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6004
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11499

end UniversalTensorSquare
end
end OAI
