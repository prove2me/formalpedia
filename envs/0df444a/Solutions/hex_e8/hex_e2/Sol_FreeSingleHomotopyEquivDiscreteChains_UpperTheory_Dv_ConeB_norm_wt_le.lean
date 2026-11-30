-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.norm_wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:14:00.163657+00:00
-- url     : https://prove2.me/submissions/799b9191-22b7-41dd-bdd6-b19195f5a8e0

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FreeSingleHomotopyEquivDiscreteChains FreeSingleHomotopyEquivDiscreteChains.UpperTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]
namespace FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
theorem _root_.solution (κ : ι → ℤ) (e : ℕ) (s : ι → ℂ) : ‖wt κ e s‖ ≤ (1 + ‖s‖) ^ (2 * e * Fintype.card ι) := by
  rw [wt, norm_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [norm_mul, norm_zpow, norm_pow, norm_div, Complex.norm_real, norm_norm]
  have h1 : (‖s w‖ / ‖s w‖) ^ κ w ≤ 1 := by
    by_cases h : ‖s w‖ = 0
    · rw [h, div_zero]
      by_cases hk : κ w = 0
      · simp [hk]
      · simp [zero_zpow _ hk]
    · rw [div_self h, one_zpow]
  have h2 : ‖s w‖ ^ (2 * e) ≤ (1 + ‖s‖) ^ (2 * e) :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_le_pi_norm s w]) _
  calc _ ≤ 1 * (1 + ‖s‖) ^ (2 * e) := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
