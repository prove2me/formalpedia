-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39493
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:14.327986+00:00
-- url     : https://prove2.me/submissions/ba607a2c-076b-4863-aceb-9f0ab3e9aab2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_f8.Thm_OAI_UniversalTensorSquare_sg18915
import Theorems.hex_8a.hex_ce.Thm_OAI_UniversalTensorSquare_sg19709

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,7,5,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18915 _root_.OAI.UniversalTensorSquare.sg19709

end UniversalTensorSquare
end
end OAI
