-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37718
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:29:27.769783+00:00
-- url     : https://prove2.me/submissions/ced126dc-10c1-4dcc-a0af-7d8b6abbd786

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_99.hex_30.Thm_OAI_UniversalTensorSquare_sg13817

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,5,5,5,5,4,4,2,2,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,6,4,4,3,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20535
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13817

end UniversalTensorSquare
end
end OAI
