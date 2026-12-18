-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21928
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:23.480645+00:00
-- url     : https://prove2.me/submissions/2c46ed9d-79c8-4339-9f45-5d5a73ac3165

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_d0.hex_ff.Thm_OAI_UniversalTensorSquare_sg7357

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,5,5,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7357

end UniversalTensorSquare
end
end OAI
