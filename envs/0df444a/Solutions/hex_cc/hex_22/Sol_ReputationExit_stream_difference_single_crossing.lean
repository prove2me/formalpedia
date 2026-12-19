-- Prove2me | solution 1 for ReputationExit.stream_difference_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:42:42.281846+00:00
-- url     : https://prove2.me/submissions/46afaf40-181a-4bac-b95f-8cf9026d2983

import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace ReputationExit

/-- **The payoff-stream difference crosses zero once from below** (proof of Proposition B.1,
pp. 40–41): for `V, V' > 0` and `0 < F < F'`, the terms `b_t = V' F'^{t+1} - V F^{t+1}` satisfy
`b_t ≥ 0 ⟺ V'/V ≥ (F/F')^{t+1}`, and there is `T ∈ ℕ` with `b_t < 0 ⟺ t < T`. -/
theorem stream_difference_single_crossing_main {V V' F F' : ℝ} (hV : 0 < V) (hV' : 0 < V')
    (hF : 0 < F) (hFF : F < F') :
    (∀ t : ℕ, 0 ≤ V' * F' ^ (t + 1) - V * F ^ (t + 1) ↔ (F / F') ^ (t + 1) ≤ V' / V) ∧
    ∃ T : ℕ, ∀ t : ℕ, V' * F' ^ (t + 1) - V * F ^ (t + 1) < 0 ↔ t < T := by
  have hF' : 0 < F' := hF.trans hFF
  have key : ∀ t : ℕ, 0 ≤ V' * F' ^ (t + 1) - V * F ^ (t + 1) ↔ (F / F') ^ (t + 1) ≤ V' / V := by
    intro t
    have hp : 0 < F' ^ (t + 1) := pow_pos hF' _
    rw [div_pow, div_le_div_iff₀ hp hV, sub_nonneg]
    constructor <;> intro h <;> linarith [mul_comm (F ^ (t + 1)) V, mul_comm V' (F' ^ (t + 1))]
  refine ⟨key, ?_⟩
  set r := F / F' with hr
  have hr0 : 0 < r := div_pos hF hF'
  have hr1 : r < 1 := (div_lt_one hF').2 hFF
  have hex : ∃ t : ℕ, r ^ (t + 1) ≤ V' / V := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hV' hV) hr1
    refine ⟨n, le_trans ?_ hn.le⟩
    exact pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n)
  classical
  refine ⟨Nat.find hex, fun t => ?_⟩
  rw [← not_le, key t]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact h (le_trans (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (Nat.find_spec hex))
  · intro ht
    exact Nat.find_min hex ht

end ReputationExit

theorem solution {V V' F F' : ℝ} (hV : 0 < V) (hV' : 0 < V')
    (hF : 0 < F) (hFF : F < F') :
    (∀ t : ℕ, 0 ≤ V' * F' ^ (t + 1) - V * F ^ (t + 1) ↔ (F / F') ^ (t + 1) ≤ V' / V) ∧
    ∃ T : ℕ, ∀ t : ℕ, V' * F' ^ (t + 1) - V * F ^ (t + 1) < 0 ↔ t < T :=
  ReputationExit.stream_difference_single_crossing_main hV hV' hF hFF
