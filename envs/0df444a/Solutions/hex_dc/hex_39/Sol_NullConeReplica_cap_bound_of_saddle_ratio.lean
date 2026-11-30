-- Prove2me | solution 1 for NullConeReplica.cap_bound_of_saddle_ratio
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:37.422315+00:00
-- url     : https://prove2.me/submissions/f65f299a-c1c3-44c1-ae5e-b149961725d2

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring



namespace NullConeReplica
noncomputable section

def purity (one two : ℝ) : ℝ := two / one ^ 2

theorem checked_cap_bound_of_saddle_ratio {Z T M θ R : ℝ} (hZ : 0 < Z) (hi : T ≤ Z)
    (hM : 0 < M) (loss : θ < 1) (regular : 1/M ≤ R)
    (comparison : R - θ/M ≤ purity Z T) : Z ≤ M/(1-θ) := by
  have lower : (1-θ)/M ≤ purity Z T := calc
    _ = 1/M - θ/M := by ring
    _ ≤ R - θ/M := sub_le_sub_right regular _
    _ ≤ _ := comparison
  have upper : purity Z T ≤ 1/Z := (div_le_div_iff₀ (sq_pos_of_pos hZ) hZ).2
    (by nlinarith only [mul_le_mul_of_nonneg_right hi hZ.le])
  have cross := (div_le_div_iff₀ hM hZ).mp (lower.trans upper)
  exact (le_div_iff₀ (sub_pos.mpr loss)).2 (by linarith only [cross])

end
end NullConeReplica

theorem solution {Z T M θ R : ℝ} (hZ : 0 < Z) (hi : T ≤ Z)
    (hM : 0 < M) (loss : θ < 1) (regular : 1/M ≤ R)
    (comparison : R - θ/M ≤ T / Z^2) : Z ≤ M/(1-θ) := by
  exact NullConeReplica.checked_cap_bound_of_saddle_ratio hZ hi hM loss regular comparison
