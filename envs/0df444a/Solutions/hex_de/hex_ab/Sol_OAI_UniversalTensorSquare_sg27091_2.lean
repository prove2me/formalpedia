-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:37.330828+00:00
-- url     : https://prove2.me/submissions/46f54f59-9c56-4760-a844-af2e82005433

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_06.hex_05.Thm_OAI_UniversalTensorSquare_sg5024
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,4,4,3,3,3,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [10,5,5,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg5024
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8861

end UniversalTensorSquare
end
end OAI
