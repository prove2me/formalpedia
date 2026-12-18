-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:02.736204+00:00
-- url     : https://prove2.me/submissions/9ffa4642-afe3-451c-a88e-2f37558d90d2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_a3.Thm_OAI_UniversalTensorSquare_sg11736
import Theorems.hex_07.hex_d5.Thm_OAI_UniversalTensorSquare_sg6401

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11736 _root_.OAI.UniversalTensorSquare.sg6401

end UniversalTensorSquare
end
end OAI
