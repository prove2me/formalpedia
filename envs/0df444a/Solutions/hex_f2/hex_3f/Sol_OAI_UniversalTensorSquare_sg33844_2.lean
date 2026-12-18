-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33844
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:26.569164+00:00
-- url     : https://prove2.me/submissions/c3944a2c-0a57-4227-94a7-9f2455884e95

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_ab.hex_a1.Thm_OAI_UniversalTensorSquare_sg16758

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,4,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20633 _root_.OAI.UniversalTensorSquare.sg16758

end UniversalTensorSquare
end
end OAI
