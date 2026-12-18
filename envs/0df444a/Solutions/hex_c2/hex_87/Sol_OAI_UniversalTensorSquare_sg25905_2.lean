-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25905
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:36.261999+00:00
-- url     : https://prove2.me/submissions/dba07766-a8ba-4ae7-82e6-37124596783a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_13.hex_81.Thm_OAI_UniversalTensorSquare_sg21317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,6,5,2,1,1] := by
  have h12 : RowSquare [4,2,1,1] [3,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg143
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21317

end UniversalTensorSquare
end
end OAI
