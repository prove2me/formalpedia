-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_invariant_under_scaling_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:36:27.269614+00:00
-- url     : https://prove2.me/submissions/4625c0c7-c128-424b-8310-6932bb21625b

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace StrongScale

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma term_eq (I : Instance n P) (G G' : GeneralSatisfaction I) (t : ℝ) (ht : 0 < t)
    (h : ∀ p, G'.μ p = t * G.μ p) (N' : Finset (Fin n)) (p q : P) :
    strongEJRTerm I G' N' p q = strongEJRTerm I G N' p q := by
  unfold strongEJRTerm
  rw [h p, h q]
  have key : ∀ c k m : ℝ, c / (k * (t * m)) = c / (k * m) / t := by
    intro c k m
    rw [div_div]; ring_nf
  rw [key, key, min_div_div_right ht.le]
  field_simp

end StrongScale

open StrongScale in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G G' : GeneralSatisfaction I) (t : ℝ) (ht : 0 < t)
    (h : ∀ p, G'.μ p = t * G.μ p) (α : ℝ) (Pstar : Finset P) :
    StrongEJRPlus I G' α Pstar ↔ StrongEJRPlus I G α Pstar := by
  unfold StrongEJRPlus
  simp only [term_eq I G G' t ht h]
