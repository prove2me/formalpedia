-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:17.238646+00:00
-- url     : https://prove2.me/submissions/f7318bcc-0c03-42c1-8c5c-8afd1344aa47

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1] [4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
