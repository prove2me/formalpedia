-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.086438+00:00
-- url     : https://prove2.me/submissions/a17b4b76-7fdd-4a65-8e31-0213ffec8527

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cf.hex_8f.Thm_OAI_UniversalTensorSquare_sg4837
import Theorems.hex_54.hex_f8.Thm_OAI_UniversalTensorSquare_sg2702

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4837 _root_.OAI.UniversalTensorSquare.sg2702

end UniversalTensorSquare
end
end OAI
