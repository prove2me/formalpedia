-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32739
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:23.23111+00:00
-- url     : https://prove2.me/submissions/d54ce734-cd7f-461d-b93f-6a6a629200b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_8b.hex_5f.Thm_OAI_UniversalTensorSquare_sg21272
import Theorems.hex_20.hex_e9.Thm_OAI_UniversalTensorSquare_sg14310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,9,9,8,8,8,2,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,3,2,2,1,1,1,1,1,1,1,1,1,1] [7,5,5,4,4,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg21272
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14310

end UniversalTensorSquare
end
end OAI
