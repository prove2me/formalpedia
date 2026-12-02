-- Prove2me | solution 1 for EmulationFeedback.invariant_budget_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:41:13.529756+00:00
-- url     : https://prove2.me/submissions/f8fbec78-d333-492a-ae60-ced9ba282ef5

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (a b c δ η R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hR : 0 ≤ R) :
    (∀ x u : Nat → ℝ, (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ u t) → x 0 ≤ R →
      (∀ t, u t ≤ c * x t + η) →
      (∀ t, x (t+1) ≤ a * x t + b * u t + δ) →
      ∀ t, x t ≤ R) ↔
    (a + b * c) * R + (δ + b * η) ≤ R := by
  have hr : 0 ≤ a + b * c := add_nonneg ha (mul_nonneg hb hc)
  constructor
  · -- (→) Use a trajectory that starts at `R` and saturates both constraints at `t = 0`:
    -- `x = R, (a+bc)R + δ + bη, 0, 0, …` and `u = cR + η, 0, 0, …`.
    intro h
    have key := h
      (fun t => match t with
        | 0 => R
        | 1 => (a + b * c) * R + (δ + b * η)
        | _ + 2 => 0)
      (fun t => match t with
        | 0 => c * R + η
        | _ + 1 => 0)
      ?_ ?_ ?_ ?_ ?_ 1
    · -- The invariance at `t = 1` is exactly the budget inequality.
      exact key
    · intro t
      rcases t with _ | _ | t
      · exact hR
      · show 0 ≤ (a + b * c) * R + (δ + b * η)
        positivity
      · exact le_refl 0
    · intro t
      rcases t with _ | t
      · show 0 ≤ c * R + η
        positivity
      · exact le_refl 0
    · exact le_refl R
    · intro t
      rcases t with _ | _ | t
      · exact le_refl (c * R + η)
      · show 0 ≤ c * ((a + b * c) * R + (δ + b * η)) + η
        positivity
      · show 0 ≤ c * 0 + η
        linarith
    · intro t
      rcases t with _ | _ | t
      · show (a + b * c) * R + (δ + b * η) ≤ a * R + b * (c * R + η) + δ
        linarith
      · show 0 ≤ a * ((a + b * c) * R + (δ + b * η)) + b * 0 + δ
        positivity
      · show 0 ≤ a * 0 + b * 0 + δ
        linarith
  · -- (←) Induction: a state within the budget `R` stays within it after one step.
    intro hbud x u hx hu hx0 hinput hstep t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      have h1 := hstep t
      have h2 : b * u t ≤ b * (c * x t + η) := mul_le_mul_of_nonneg_left (hinput t) hb
      have h3 : (a + b * c) * x t ≤ (a + b * c) * R := mul_le_mul_of_nonneg_left ih hr
      linarith
