-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29651
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:44.644564+00:00
-- url     : https://prove2.me/submissions/840a67da-a568-404b-839a-4145f02a4b1f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_b3.hex_23.Thm_OAI_UniversalTensorSquare_sg10498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10498

end UniversalTensorSquare
end
end OAI
