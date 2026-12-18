-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30475
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:28.160625+00:00
-- url     : https://prove2.me/submissions/88c96429-977d-4bcd-a3af-63a5748aae2e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_e0.Thm_OAI_UniversalTensorSquare_sg12688
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,3,2,2,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12688 _root_.OAI.UniversalTensorSquare.sg5276

end UniversalTensorSquare
end
end OAI
