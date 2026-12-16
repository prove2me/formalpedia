-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5633
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:39.471489+00:00
-- url     : https://prove2.me/submissions/4e271e4a-fddd-4937-8a00-46f9cc6df6bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3d.hex_33.Thm_OAI_UniversalTensorSquare_sg378
import Theorems.hex_35.hex_c4.Thm_OAI_UniversalTensorSquare_sg903

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1,1,1,1,1,1,1] [7,7,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg378 _root_.OAI.UniversalTensorSquare.sg903

end UniversalTensorSquare
end
end OAI
