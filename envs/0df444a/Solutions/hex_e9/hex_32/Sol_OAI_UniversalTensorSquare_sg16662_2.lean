-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16662
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:12.078539+00:00
-- url     : https://prove2.me/submissions/f06a42a1-9f92-4203-a24e-f6e7e6cae95e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d0.hex_52.Thm_OAI_UniversalTensorSquare_sg3691
import Theorems.hex_00.hex_ba.Thm_OAI_UniversalTensorSquare_sg4074

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,4,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3691 _root_.OAI.UniversalTensorSquare.sg4074

end UniversalTensorSquare
end
end OAI
