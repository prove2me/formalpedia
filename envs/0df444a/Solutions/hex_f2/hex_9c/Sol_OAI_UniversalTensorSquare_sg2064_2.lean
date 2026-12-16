-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2064
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:36.147489+00:00
-- url     : https://prove2.me/submissions/0c54583d-48fe-4269-8f03-3822fa670c39

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [5,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg36 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
