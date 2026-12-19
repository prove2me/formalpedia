-- Prove2me | solution 1 for LogUtilityMarketMaker.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:50:05.902291+00:00
-- url     : https://prove2.me/submissions/ba39152c-6cb5-482d-9aa3-5bda87026417

import Mathlib
import Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch
open LogUtilityMarketMaker

theorem solution (C0 : ℝ) (hC0 : 0 < C0) (qmax : ℝ) (hqmax : 0 ≤ qmax) (ε : ℝ) (hε : 0 < ε)
    (uhat : ℕ → ℝ → ℝ) :
    ∀ k : ℕ, RoundExecuted C0 ε qmax uhat k → k < roundsT ε := by
  have invariant (k : ℕ) (a b : ℝ) (h : alg2State C0 ε qmax uhat k = .active a b)
      (hr : Real.exp ε < b / a) : 0 < a ∧ 2^k * (b-a) ≤ a := by
    induction k generalizing a b with
    | zero =>
      rw [alg2State] at h
      cases h
      have hl := le_max_left qmax C0
      have hu := le_max_right qmax C0
      rw [pow_zero, one_mul]
      exact ⟨hC0.trans_le hu, by linarith⟩
    | succ k ih =>
      rw [alg2State] at h
      cases hs : alg2State C0 ε qmax uhat k with
      | broke c => rw [hs, alg2Step] at h; contradiction
      | active l u =>
        rw [hs, alg2Step] at h
        split at h
        · rename_i run
          obtain ⟨hl, hb⟩ := ih l u hs run
          have hlu : l < u := by
            have h₁ := (lt_div_iff₀ hl).mp run
            have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) hl.le
            nlinarith [mul_pos hε hl]
          split at h
          · cases h; rw [pow_succ]; exact ⟨hl, by linarith⟩
          · split at h
            · cases h; rw [pow_succ]; constructor <;> linarith
            · contradiction
        · cases h; contradiction
  rintro k ⟨a,b,hs,hr⟩
  obtain ⟨ha,hw⟩ := invariant k a b hs hr
  have hgap : ε*a < b-a := by
    linarith [(lt_div_iff₀ ha).mp hr, mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) ha.le]
  rw [roundsT, Nat.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),
    Real.rpow_natCast, lt_div_iff₀ hε]
  apply lt_of_mul_lt_mul_right _ ha.le
  rw [mul_assoc, one_mul]
  exact (mul_lt_mul_of_pos_left hgap (by positivity : (0:ℝ) < 2^k)).trans_le hw
