-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.norm_det_le_factorial_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:27.958223+00:00
-- url     : https://prove2.me/submissions/c7f1e09c-3373-474c-84ee-1f08c43b6996

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution {a : ℕ} (P : Matrix (Fin a) (Fin a) ℂ) (c : Fin a → ℝ)
    (hc : ∀ r s, ‖P r s‖ ≤ c r) : ‖P.det‖ ≤ a.factorial * ∏ r, c r := by
  rw [det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin a), Equiv.Perm.sign σ • ∏ i, P (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin a), ‖Equiv.Perm.sign σ • ∏ i, P (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin a), ∏ r, c r := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖Equiv.Perm.sign σ • ∏ i, P (σ i) i‖ = ∏ i, ‖P (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
        rw [h1, ← Equiv.prod_comp σ c]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hc _ _
    _ = a.factorial * ∏ r, c r := by
        simp [Finset.card_univ, Fintype.card_perm]
end GlobalTheory.CompanionTheory.Twist.FullRank
