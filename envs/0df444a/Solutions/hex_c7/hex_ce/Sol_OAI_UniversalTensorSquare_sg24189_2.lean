-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24189
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:38.968836+00:00
-- url     : https://prove2.me/submissions/64e95d18-54ad-42f0-ad91-c71170dee878

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_e8.hex_c2.Thm_OAI_UniversalTensorSquare_sg21326

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg21326

end UniversalTensorSquare
end
end OAI
