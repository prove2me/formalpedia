-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29666
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:03.919025+00:00
-- url     : https://prove2.me/submissions/08f5ca0e-299a-4f40-99c7-e51fe9331318

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_39.hex_11.Thm_OAI_UniversalTensorSquare_sg10273

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,4,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10273

end UniversalTensorSquare
end
end OAI
