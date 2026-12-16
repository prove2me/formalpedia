-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:32.599784+00:00
-- url     : https://prove2.me/submissions/febf72f9-853b-4f2e-a170-24ecde0111c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_54.hex_27.Thm_OAI_UniversalTensorSquare_sg155

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [6,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg155

end UniversalTensorSquare
end
end OAI
