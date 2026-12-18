-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:46.105506+00:00
-- url     : https://prove2.me/submissions/29969bca-88e0-43ea-977f-8008964d603d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_18.hex_bb.Thm_OAI_UniversalTensorSquare_sg10215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,5,5,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10215

end UniversalTensorSquare
end
end OAI
