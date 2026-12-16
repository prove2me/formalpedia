-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3687
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:34.157863+00:00
-- url     : https://prove2.me/submissions/41376edf-b82c-4b84-88a4-e3dec91409b1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,2,1,1] [3,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
