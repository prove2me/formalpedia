-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22761
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:12.767292+00:00
-- url     : https://prove2.me/submissions/3dc9e713-6b73-4f81-b290-fe190da843fc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_a1.Thm_OAI_UniversalTensorSquare_sg14307
import Theorems.hex_af.hex_1e.Thm_OAI_UniversalTensorSquare_sg1812

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,5,5,2,2,2,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14307 _root_.OAI.UniversalTensorSquare.sg1812

end UniversalTensorSquare
end
end OAI
