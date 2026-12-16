-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2550
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:08.814488+00:00
-- url     : https://prove2.me/submissions/449ed265-8c38-4685-81b6-2719277c34f3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1,1] [4,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
