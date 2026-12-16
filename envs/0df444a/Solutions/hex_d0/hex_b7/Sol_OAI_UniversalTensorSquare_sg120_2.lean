-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg120
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:15.708314+00:00
-- url     : https://prove2.me/submissions/5d1e6b2b-e09e-43b6-b016-e8913c23b9ec

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,1,1,1] [5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg6

end UniversalTensorSquare
end
end OAI
