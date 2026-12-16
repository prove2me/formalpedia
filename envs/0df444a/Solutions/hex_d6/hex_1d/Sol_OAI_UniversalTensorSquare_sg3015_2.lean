-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:19.174555+00:00
-- url     : https://prove2.me/submissions/16cd380b-f01d-4b55-b5f8-bf74020df4b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3c.hex_47.Thm_OAI_UniversalTensorSquare_sg194
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg194 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
