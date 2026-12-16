-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1391
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:50.797758+00:00
-- url     : https://prove2.me/submissions/f8f104e4-2fc5-4610-a7e9-9d3bc5a2eec8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_82.hex_af.Thm_OAI_UniversalTensorSquare_sg313

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1] [5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg313

end UniversalTensorSquare
end
end OAI
