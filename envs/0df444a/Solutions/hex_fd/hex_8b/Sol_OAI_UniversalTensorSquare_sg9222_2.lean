-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9222
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.688478+00:00
-- url     : https://prove2.me/submissions/dad0485f-dd5b-49ba-99cf-2e7bdc1677f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_4a.hex_18.Thm_OAI_UniversalTensorSquare_sg536
import Theorems.hex_5c.hex_4e.Thm_OAI_UniversalTensorSquare_sg2373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [5,5,5,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg536 _root_.OAI.UniversalTensorSquare.sg2373

end UniversalTensorSquare
end
end OAI
