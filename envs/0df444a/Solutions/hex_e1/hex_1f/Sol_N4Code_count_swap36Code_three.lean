-- Prove2me | solution 1 for N4Code.count_swap36Code_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:54.617587+00:00
-- url     : https://prove2.me/submissions/c6e329d8-f507-4fc8-8246-57fb4ef7e1f9

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_46.hex_37.Thm_N4Code_swapVal36_idem
import Theorems.hex_14.hex_53.Thm_N4Code_colVal_swap36Code
import Theorems.hex_b1.hex_74.Thm_N4Code_count_involution_map


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap36Code C) 3 = count C 6 := by
  simpa [swapVal36] using
    (count_involution_map C (swap36Code C) swapVal36 (colVal_swap36Code C htypes) swapVal36_idem 3)
end N4Code
