-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1429
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:51.703513+00:00
-- url     : https://prove2.me/submissions/e076a09c-dfd4-4ecb-9965-b2b9a61fc0d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,1,1] [4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg615

end UniversalTensorSquare
end
end OAI
