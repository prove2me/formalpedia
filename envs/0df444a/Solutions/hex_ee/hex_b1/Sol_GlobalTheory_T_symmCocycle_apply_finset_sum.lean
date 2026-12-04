-- Prove2me | solution 1 for GlobalTheory.T.symmCocycle_apply_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T01:59:29.285041+00:00
-- url     : https://prove2.me/submissions/6baa1f78-514c-4a96-83b9-cea32afb244c

import Mathlib
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmCocycleApplyFinsetSum
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_fe.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmCocycleApplyFinsetSumStatement
import Theorems.hex_38.hex_87.Thm_GlobalTheory_symmCocycle_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
theorem solution : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (γ : A → A → B), (∀ x y, γ x y = γ y x) → (∀ x y z, γ y z - γ (x + y) z + γ x (y + z) - γ x y = 0) → γ 0 0 = 0 → ∀ (d : ℕ) (x y : Fin d → A), γ (∑ m, x m) (∑ m, y m) = ∑ m, γ (x m) (y m) + ((∑ m, γ (∑ j ∈ Finset.univ.filter (· < m), (x j + y j)) (x m + y m)) - (∑ m, γ (∑ j ∈ Finset.univ.filter (· < m), x j) (x m)) - ∑ m, γ (∑ j ∈ Finset.univ.filter (· < m), y j) (y m)) := by
  first | exact @GlobalTheory.symmCocycle_sum | (intros; apply GlobalTheory.symmCocycle_sum <;> all_goals assumption)
