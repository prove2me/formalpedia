-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30353
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:19.278984+00:00
-- url     : https://prove2.me/submissions/4ffe6efe-a5e1-4845-b8ee-2339dd7be2f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_ef.hex_20.Thm_OAI_UniversalTensorSquare_sg10492

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,4,3,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10492

end UniversalTensorSquare
end
end OAI
