-- Prove2me | solution 1 for MajorityDepthThree.Exact.simultaneous_cover_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:30:08.829789+00:00
-- url     : https://prove2.me/submissions/16a573f9-b865-442c-b9f4-6b3f0b8d14d5

import Theorems.hex_e5.hex_ac.Thm_MajorityDepthThree_Exact_Cover_inductive_step
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants

set_option autoImplicit false

open MajorityDepthThree.Exact

theorem solution {α : Type} [DecidableEq α] (V : Finset α)
    (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) :
    coverValue (transversals V F) r q ≤ c₀ * p ^ V.card ∧
    (1 ≤ twoClauseCount F → coverValue (transversals V F) r q ≤ c₁ * p ^ V.card) ∧
    (2 ≤ twoClauseCount F → coverValue (transversals V F) r q ≤ c₂ * p ^ V.card) ∧
    (3 ≤ twoClauseCount F → coverValue (transversals V F) r q ≤ c₃ * p ^ V.card) := by
  have hIH : ∀ n, CoverIH α n := by
    intro n
    induction n with
    | zero => intro V F h; omega
    | succ n ih =>
      intro V F hV hv hm hw
      rcases Nat.lt_succ_iff_lt_or_eq.mp hV with h | h
      · exact ih V F h hv hm hw
      · exact Cover.inductive_step V F hv hm hw (h ▸ ih)
  have key := Cover.inductive_step V F hv hm hw (hIH _)
  obtain ⟨-, -, -, -, -, hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hanti,
    hb0, hb1, hb2, hb3⟩ := Cover.constants
  have hpn : 0 ≤ p ^ V.card := pow_nonneg hp.le _
  have step : ∀ i, i ≤ twoClauseCount F →
      coverValue (transversals V F) r q ≤ coverBudget i * p ^ V.card := fun i hi =>
    key.trans (mul_le_mul_of_nonneg_right (hanti _ _ hi) hpn)
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := step 0 (Nat.zero_le _)
    rwa [hb0, show (1 : ℝ) = c₀ from rfl] at this
  · have := step 1 h; rwa [hb1] at this
  · have := step 2 h; rwa [hb2] at this
  · have := step 3 h; rwa [hb3 3 le_rfl] at this
