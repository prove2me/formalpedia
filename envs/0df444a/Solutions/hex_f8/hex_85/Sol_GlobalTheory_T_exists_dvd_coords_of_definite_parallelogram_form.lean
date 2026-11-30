-- Prove2me | solution 1 for GlobalTheory.T.exists_dvd_coords_of_definite_parallelogram_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:24:11.103797+00:00
-- url     : https://prove2.me/submissions/b9d517c9-76d6-4fa1-9f78-9d9ddbbae01c

import Mathlib
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdCoordsOfDefiniteParallelogramForm
import Mathlib
import Definitions.hex_c1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdCoordsOfDefiniteParallelogramFormStatement
import Theorems.hex_ce.hex_6e.Thm_GlobalTheory_exists_dvd_coords_of_definite_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [AddCommGroup E] (H : AddSubgroup E) (Q : E → ℤ), (∀ f g, Q (f + g) + Q (f - g) = 2 * Q f + 2 * Q g) → (∀ f, 0 ≤ Q f) → (∀ f ∈ H, Q f = 0 → f = 0) → ∀ (n : ℕ) (u : Fin n → E), (∀ i, u i ∈ H) → LinearIndependent ℤ u → ∃ e : ℕ, 0 < e ∧ ∀ (k : ℕ) (m : Fin n → ℤ) (h : E), h ∈ H → k • h = ∑ i, m i • u i → ∀ i, (k : ℤ) ∣ e * m i := by
  first | exact @GlobalTheory.exists_dvd_coords_of_definite_form | exact GlobalTheory.exists_dvd_coords_of_definite_form | (intros; apply GlobalTheory.exists_dvd_coords_of_definite_form <;> assumption)
end _root_.GlobalTheory.T
