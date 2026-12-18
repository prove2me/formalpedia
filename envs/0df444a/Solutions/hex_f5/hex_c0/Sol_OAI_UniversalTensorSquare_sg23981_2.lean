-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23981
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:24.17459+00:00
-- url     : https://prove2.me/submissions/f2521237-0b7c-4f43-a03d-d2c1d097944f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_53.Thm_OAI_UniversalTensorSquare_sg8365
import Theorems.hex_5a.hex_c0.Thm_OAI_UniversalTensorSquare_sg10639

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,6,5,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8365 _root_.OAI.UniversalTensorSquare.sg10639

end UniversalTensorSquare
end
end OAI
