-- Prove2me | solution 1 for MixedPB.value_based_payment_antitone_in_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:37:54.647359+00:00
-- url     : https://prove2.me/submissions/b33f8215-2dac-4edc-977b-2e925ca3474a

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (pre : Finset P)
    (v v' : ℝ) (hvv' : v ≤ v') (i : Fin n) :
    valueBasedPayment I μ pre v' i ≤ valueBasedPayment I μ pre v i := by
  unfold valueBasedPayment
  apply Finset.sum_le_sum
  intro q _
  have hvq : 0 < projectValue I μ q := by
    unfold projectValue
    have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
      exact_mod_cast (I.support_nonempty q).card_pos
    have := hμ q; have := I.cost_pos q
    positivity
  exact div_le_div_of_nonneg_left (hμ q).le (hvq.trans_le (le_max_left _ _))
    (max_le_max le_rfl hvv')
