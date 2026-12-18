-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24571
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:45.073111+00:00
-- url     : https://prove2.me/submissions/b0f02b12-040f-4c3f-8a07-7fdb4e84f71e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_c9.Thm_OAI_UniversalTensorSquare_sg8884
import Theorems.hex_4d.hex_46.Thm_OAI_UniversalTensorSquare_sg8986

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,5,5,5,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8884 _root_.OAI.UniversalTensorSquare.sg8986

end UniversalTensorSquare
end
end OAI
