-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg910
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.760211+00:00
-- url     : https://prove2.me/submissions/77f5879e-a1c5-4253-bfcd-c13f7e414ab3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_25.hex_64.Thm_OAI_UniversalTensorSquare_sg54

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,2,1,1,1] [1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg54

end UniversalTensorSquare
end
end OAI
