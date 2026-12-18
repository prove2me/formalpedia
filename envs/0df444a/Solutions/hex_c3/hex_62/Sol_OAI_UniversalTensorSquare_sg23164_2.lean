-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23164
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:14.427486+00:00
-- url     : https://prove2.me/submissions/10bfe665-e469-4eab-a8b0-735494e16577

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_43.Thm_OAI_UniversalTensorSquare_sg6369
import Theorems.hex_de.hex_f3.Thm_OAI_UniversalTensorSquare_sg7155

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,6,4,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6369 _root_.OAI.UniversalTensorSquare.sg7155

end UniversalTensorSquare
end
end OAI
