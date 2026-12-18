-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:16.857717+00:00
-- url     : https://prove2.me/submissions/c7f1e1dd-7ff8-46eb-8d00-ad6fd635b9ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,3,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
