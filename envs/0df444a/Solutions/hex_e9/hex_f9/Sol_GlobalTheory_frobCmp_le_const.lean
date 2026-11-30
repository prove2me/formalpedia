-- Prove2me | solution 1 for GlobalTheory.frobCmp_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:52.636393+00:00
-- url     : https://prove2.me/submissions/2c8c2bf5-d9e7-43ab-8343-792458e6f8a9

import Mathlib
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentity
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_frobCmp_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Frobenius
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ r * ε := by
  have hsq : ‖A‖ ^ 2 ≤ ((r : ℝ) * ε) ^ 2 := by
    rw [frobCmp_normSq]
    calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin r, ∑ _j : Fin r, ε ^ 2 := by
          gcongr with i _ j _
          exact h i j
      _ = ((r : ℝ) * ε) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have : 0 ≤ (r : ℝ) * ε := by positivity
  nlinarith [norm_nonneg A]
end GlobalTheory
