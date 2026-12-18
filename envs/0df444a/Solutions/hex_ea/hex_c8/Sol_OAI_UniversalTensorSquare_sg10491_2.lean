-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10491
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:51.785088+00:00
-- url     : https://prove2.me/submissions/60cad7ec-2258-4436-a52e-8b93fd1cbb69

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,7,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1335 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
