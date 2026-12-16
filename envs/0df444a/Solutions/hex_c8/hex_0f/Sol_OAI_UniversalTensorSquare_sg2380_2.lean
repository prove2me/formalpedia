-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2380
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:07.564311+00:00
-- url     : https://prove2.me/submissions/4e9491f1-ad92-4851-a813-a9f157bf4378

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1] [4,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
