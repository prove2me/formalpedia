-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24817
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:09.211867+00:00
-- url     : https://prove2.me/submissions/8e51cd25-6c61-4850-adfb-6d12fb22b180

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_63.hex_02.Thm_OAI_UniversalTensorSquare_sg10219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,4,3,3,3,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [8,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg12
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10219

end UniversalTensorSquare
end
end OAI
