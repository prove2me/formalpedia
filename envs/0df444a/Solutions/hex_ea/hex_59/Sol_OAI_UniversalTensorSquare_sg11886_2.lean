-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11886
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:52.154389+00:00
-- url     : https://prove2.me/submissions/5501254b-4d3c-4932-93c8-40ecf079dd02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_73.hex_b5.Thm_OAI_UniversalTensorSquare_sg2063

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,3,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [7,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg241 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2063

end UniversalTensorSquare
end
end OAI
