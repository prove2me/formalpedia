-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29360
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:39.274204+00:00
-- url     : https://prove2.me/submissions/4a97f3aa-9295-4628-a427-696160a37669

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_78.hex_4d.Thm_OAI_UniversalTensorSquare_sg21120

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,3,3,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [5,3,1,1] [5,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg143 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21120

end UniversalTensorSquare
end
end OAI
