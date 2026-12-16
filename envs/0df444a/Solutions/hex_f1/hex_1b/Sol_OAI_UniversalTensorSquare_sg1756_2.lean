-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1756
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:56.017491+00:00
-- url     : https://prove2.me/submissions/77918b4f-4e66-4405-a048-01197918fe69

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_22.hex_59.Thm_OAI_UniversalTensorSquare_sg265

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg265

end UniversalTensorSquare
end
end OAI
