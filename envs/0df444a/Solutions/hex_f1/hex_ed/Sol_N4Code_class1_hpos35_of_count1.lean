-- Prove2me | solution 1 for N4Code.class1_hpos35_of_count1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:07.635673+00:00
-- url     : https://prove2.me/submissions/e7883ca2-6ded-47de-81d8-889906bdeb9e

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h65 : count C 6 < count C 5) :
    2 ≤ count C 3 + count C 5 := by
  by_contra hlt
  have hsumle : count C 3 + count C 5 ≤ 1 := by omega
  have hc3z : count C 3 = 0 := by omega
  have hc5ge : 1 ≤ count C 5 := by omega
  have hc5e : Even (count C 5) := (hpar53.2) (by rw [hc3z]; exact ⟨0, rfl⟩)
  rcases hc5e with ⟨k, hk⟩
  omega
end N4Code
