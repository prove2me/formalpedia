-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12293
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:00.782799+00:00
-- url     : https://prove2.me/submissions/21bbdfdd-71bb-41ee-b52c-324fb05a1a74

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_e6.Thm_OAI_UniversalTensorSquare_sg2585
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [9,4,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2585 _root_.OAI.UniversalTensorSquare.sg776

end UniversalTensorSquare
end
end OAI
