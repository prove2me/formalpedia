-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27262
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:36.278414+00:00
-- url     : https://prove2.me/submissions/cdcc46d0-0003-4258-a42c-1085ee4a31fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_32.hex_74.Thm_OAI_UniversalTensorSquare_sg11500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,5,3,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6900 _root_.OAI.UniversalTensorSquare.sg11500

end UniversalTensorSquare
end
end OAI
