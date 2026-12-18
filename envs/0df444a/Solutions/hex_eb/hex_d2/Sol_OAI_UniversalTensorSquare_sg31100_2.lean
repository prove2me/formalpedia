-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:37.670596+00:00
-- url     : https://prove2.me/submissions/c4df3b3d-6d2b-48bf-9401-f6c29e2f413e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_ba.hex_25.Thm_OAI_UniversalTensorSquare_sg9349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,6,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8798 _root_.OAI.UniversalTensorSquare.sg9349

end UniversalTensorSquare
end
end OAI
