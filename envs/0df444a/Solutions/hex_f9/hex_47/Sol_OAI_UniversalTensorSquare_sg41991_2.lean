-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41991
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:28.122213+00:00
-- url     : https://prove2.me/submissions/ef3b1759-30f5-48e1-b1e0-5478fddaf344

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_f6.hex_20.Thm_OAI_UniversalTensorSquare_sg19116

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,8,5,5,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg19116

end UniversalTensorSquare
end
end OAI
