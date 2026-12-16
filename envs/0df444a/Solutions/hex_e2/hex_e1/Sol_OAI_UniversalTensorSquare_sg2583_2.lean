-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:49.699059+00:00
-- url     : https://prove2.me/submissions/b2da3361-ed7e-4b1e-9756-53b4075044da

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,1,1,1,1,1,1] [4,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg35 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
