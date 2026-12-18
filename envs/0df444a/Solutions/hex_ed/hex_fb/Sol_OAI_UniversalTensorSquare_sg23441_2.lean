-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23441
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.801709+00:00
-- url     : https://prove2.me/submissions/c85d3bf2-18ee-43a3-b6f8-5d26ba7c13ea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_3b.Thm_OAI_UniversalTensorSquare_sg7491
import Theorems.hex_ad.hex_3e.Thm_OAI_UniversalTensorSquare_sg6225

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,3,2,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7491 _root_.OAI.UniversalTensorSquare.sg6225

end UniversalTensorSquare
end
end OAI
