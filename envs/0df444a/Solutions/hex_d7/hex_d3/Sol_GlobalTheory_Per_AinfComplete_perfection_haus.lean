-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.perfection_haus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:11:16.514649+00:00
-- url     : https://prove2.me/submissions/eb8e4b8f-047d-47e4-bc5f-b3f99826aa91

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Theorems.hex_df.hex_18.Thm_GlobalTheory_Per_AinfComplete_coeff_pow_eq_zero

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
theorem _root_.solution {y : Perfection R p} (hy : IsNilpotent (Perfection.coeff R p 0 y))
    (x : Perfection R p) (hx : ∀ n, y ^ n ∣ x) : x = 0 := by
  obtain ⟨m, hm⟩ := hy
  ext n
  obtain ⟨c, rfl⟩ := hx (p ^ n * m)
  rw [map_mul, map_pow, coeff_pow_eq_zero hm n _ le_rfl, zero_mul, map_zero]
end GlobalTheory.Per.AinfComplete
