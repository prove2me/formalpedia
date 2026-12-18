-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38450
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:47.63176+00:00
-- url     : https://prove2.me/submissions/72b51abc-697b-4dff-a54e-48c00cbb9f3c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_5e.hex_ec.Thm_OAI_UniversalTensorSquare_sg20085

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,5,5,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18914 _root_.OAI.UniversalTensorSquare.sg20085

end UniversalTensorSquare
end
end OAI
