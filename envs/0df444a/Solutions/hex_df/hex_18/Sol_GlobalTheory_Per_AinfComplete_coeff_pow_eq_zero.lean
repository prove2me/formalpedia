-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.coeff_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:00:02.112483+00:00
-- url     : https://prove2.me/submissions/88e8d6ef-dde3-4857-878e-7f3e36914bd9

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Theorems.hex_48.hex_1d.Thm_GlobalTheory_Per_AinfComplete_coeff_pow_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
namespace GlobalTheory.Per.AinfComplete
theorem _root_.solution {y : Perfection R p} {m : ℕ} (hm : Perfection.coeff R p 0 y ^ m = 0)
    (n N : ℕ) (hN : p ^ n * m ≤ N) : Perfection.coeff R p n y ^ N = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [pow_add, pow_mul, coeff_pow_self, hm, zero_mul]
end GlobalTheory.Per.AinfComplete
