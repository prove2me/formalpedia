-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11980
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:44.102266+00:00
-- url     : https://prove2.me/submissions/b10b9230-713e-4b19-938e-b9590bbf69bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765
import Theorems.hex_9f.hex_9d.Thm_OAI_UniversalTensorSquare_sg2055

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,4,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg765
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2055

end UniversalTensorSquare
end
end OAI
