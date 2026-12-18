-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27109
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:18.445939+00:00
-- url     : https://prove2.me/submissions/f975a780-6527-4e11-8653-c887d82c81d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_e0.Thm_OAI_UniversalTensorSquare_sg8550
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,4,3,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8550 _root_.OAI.UniversalTensorSquare.sg10105

end UniversalTensorSquare
end
end OAI
