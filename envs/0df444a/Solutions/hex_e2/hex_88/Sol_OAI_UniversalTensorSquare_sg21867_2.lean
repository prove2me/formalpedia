-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21867
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:56.484309+00:00
-- url     : https://prove2.me/submissions/d0dc4ef1-2e98-42e3-9179-e24bc431e913

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410
import Theorems.hex_83.hex_a9.Thm_OAI_UniversalTensorSquare_sg6798

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,5,5,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6410 _root_.OAI.UniversalTensorSquare.sg6798

end UniversalTensorSquare
end
end OAI
