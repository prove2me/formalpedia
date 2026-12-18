-- Prove2me | solution 1 for PriorAgnosticAgg.report_logodds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:21:15.14986+00:00
-- url     : https://prove2.me/submissions/64b4c843-37f0-412a-ba69-4a034abfaea7

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

theorem binRegret_simple_avg_instance :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) 0 1 (1/2) 0 1 (1/2) (1/2) = 1 / 16 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

theorem report_logodds (θ₁ θ₂ lam a b : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha : 0 < a) (hb : 0 < b) :
    Real.log ((wavg ((1 - lam) * a) (lam * b) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a) (lam * b) θ₁ θ₂)) =
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) + Real.log (b / a) := by
  have hD : 0 < θ₂ - θ₁ := by linarith
  have hl1' : 0 < 1 - lam := by linarith
  have key : ∀ a b : ℝ, 0 < a → 0 < b → (wavg a b θ₁ θ₂ - θ₁) / (θ₂ - wavg a b θ₁ θ₂) = b / a := by
    intro a b ha hb
    unfold wavg
    have hab : 0 < a + b := by linarith
    rw [div_eq_div_iff (by
      rw [sub_div' (by positivity)]; apply ne_of_gt; apply div_pos _ hab; nlinarith [mul_pos ha hD])
      ha.ne']
    field_simp; ring
  have r0 : ((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂)) = lam / (1 - lam) := by
    rw [div_eq_div_iff (by nlinarith) hl1'.ne']; ring
  rw [key _ _ (by positivity) (by positivity), r0, ← Real.log_mul (by positivity) (by positivity)]
  congr 1; field_simp

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ lam a b : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha : 0 < a) (hb : 0 < b) :
    Real.log ((wavg ((1 - lam) * a) (lam * b) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a) (lam * b) θ₁ θ₂)) =
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) + Real.log (b / a) :=
  report_logodds θ₁ θ₂ lam a b hθ hl0 hl1 ha hb
