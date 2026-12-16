-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4329
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:19.988107+00:00
-- url     : https://prove2.me/submissions/5b38bcf7-1d3d-4bdb-a306-1b6af2215aee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_c5.hex_b7.Thm_OAI_UniversalTensorSquare_sg834

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,2] [3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg834

end UniversalTensorSquare
end
end OAI
