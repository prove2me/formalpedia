-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6772
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:54.092704+00:00
-- url     : https://prove2.me/submissions/f62a8628-2688-4681-8b02-dac8d45fd35b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586
import Theorems.hex_9e.hex_50.Thm_OAI_UniversalTensorSquare_sg1423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg586 _root_.OAI.UniversalTensorSquare.sg1423

end UniversalTensorSquare
end
end OAI
