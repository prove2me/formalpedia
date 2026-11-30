-- Prove2me | solution 1 for Nikodym.MultiQuad.one_le_sqrt_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:27:48.882525+00:00
-- url     : https://prove2.me/submissions/dd3ca23f-e9fc-44ba-8c2c-f284da56310a

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    1 ≤ Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by
  rw [Real.one_le_sqrt, ← Nat.cast_prod]
  exact_mod_cast one_le_prod' fun j _ ↦ (hr1 j).le
end Nikodym.MultiQuad
