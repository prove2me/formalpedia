-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg728
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:56.259248+00:00
-- url     : https://prove2.me/submissions/729b4a10-f23d-47cb-8384-66fb51678d1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_14.hex_3a.Thm_OAI_UniversalTensorSquare_sg46

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,2,1,1,1,1] [7,3] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,2] [4,1] 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg46

end UniversalTensorSquare
end
end OAI
