-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18217
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.63135+00:00
-- url     : https://prove2.me/submissions/b9478cde-a636-466c-91c6-11933ada1efb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c2.hex_02.Thm_OAI_UniversalTensorSquare_sg3545
import Theorems.hex_c7.hex_03.Thm_OAI_UniversalTensorSquare_sg4321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,6,5,5,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3545 _root_.OAI.UniversalTensorSquare.sg4321

end UniversalTensorSquare
end
end OAI
