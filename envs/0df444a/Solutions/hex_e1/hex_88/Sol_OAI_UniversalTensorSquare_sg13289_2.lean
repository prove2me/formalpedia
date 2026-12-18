-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13289
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:18.139636+00:00
-- url     : https://prove2.me/submissions/189b9571-7eef-4801-89af-4af54b80b45f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_23.hex_30.Thm_OAI_UniversalTensorSquare_sg6874

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,5,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [3,3] [4,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg6874

end UniversalTensorSquare
end
end OAI
