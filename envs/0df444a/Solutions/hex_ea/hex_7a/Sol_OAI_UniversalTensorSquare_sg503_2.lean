-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg503
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:58.453981+00:00
-- url     : https://prove2.me/submissions/5fbe9385-8548-494e-85a4-35647f87ca4d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1] [5,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg36

end UniversalTensorSquare
end
end OAI
