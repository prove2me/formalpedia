-- Prove2me | solution 1 for GlobalTheory.T.ker_reduction_le_range_reduction_of_mul_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:19.648353+00:00
-- url     : https://prove2.me/submissions/576ba04b-aba8-4c01-9f57-46fda606390e

import Mathlib
import Definitions.hex_32.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmul
import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Theorems.hex_71.hex_eb.Thm_GlobalTheory_ker_map_subset_range_map_of_mul_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] {k : Type} [Field k] (r : O →+* k), Function.Surjective r → ∀ {n : ℕ} (M N : Matrix (Fin n) (Fin n) O) (π : O), π ≠ 0 → (∀ t : O, r t = 0 → ∃ s, t = π * s) → M * N = π • (1 : Matrix (Fin n) (Fin n) O) → ∀ (v : Fin n → k), N.map r *ᵥ v = 0 → ∃ u, v = M.map r *ᵥ u := by
  first | exact @GlobalTheory.ker_map_subset_range_map_of_mul_eq_smul | exact GlobalTheory.ker_map_subset_range_map_of_mul_eq_smul | (intros; apply GlobalTheory.ker_map_subset_range_map_of_mul_eq_smul <;> assumption)
end _root_.GlobalTheory.T
