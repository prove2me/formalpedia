-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25613
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:46.365518+00:00
-- url     : https://prove2.me/submissions/3e7ecd6e-ef8a-4984-ae6f-ee1f45f36393

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_a0.hex_77.Thm_OAI_UniversalTensorSquare_sg10283

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10283

end UniversalTensorSquare
end
end OAI
