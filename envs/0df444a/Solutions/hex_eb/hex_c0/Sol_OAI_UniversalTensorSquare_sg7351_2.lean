-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7351
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:36.162116+00:00
-- url     : https://prove2.me/submissions/d22d2343-1691-4d64-a9ed-01c0395db36e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3d.hex_33.Thm_OAI_UniversalTensorSquare_sg378
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg378 _root_.OAI.UniversalTensorSquare.sg1756

end UniversalTensorSquare
end
end OAI
