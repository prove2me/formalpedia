-- Prove2me | solution 1 for MixedPB.multiwinner_ejr_plus_iff_ejr_plus_up_to_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:44:09.642184+00:00
-- url     : https://prove2.me/submissions/b6db8e23-3c5f-481b-8dd0-821e16dbd9d0

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB.MWEquivLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma sat_eq_card (I : Instance n P) (hc : ∀ p, I.cost p = 1) (i : Fin n) (S : Finset P) :
    costSatisfaction I i S = ((S ∩ I.approvals i).card : ℝ) := by
  simp [costSatisfaction, costSet, hc]

lemma key (x : ℝ) (m : ℕ) : x < (m : ℝ) + 1 ↔ ((Int.floor x : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((Int.floor x : ℤ) : ℝ) ≤ (m : ℝ) ↔ Int.floor x ≤ (m : ℤ) := by
    rw [show (m : ℝ) = ((m : ℤ) : ℝ) by simp]; exact Int.cast_le
  rw [h1, Int.floor_le_iff]; push_cast; rfl

end MixedPB.MWEquivLemma

open MixedPB MixedPB.MWEquivLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (α : ℝ) (Pstar : Finset P) :
    EJRPlus I α Pstar ↔ MultiwinnerEJRPlus I α Pstar := by
  have hc := hI.1
  constructor
  · intro h N' hN p hp
    obtain ⟨i, hi, hlt⟩ := h N' hN p hp
    refine ⟨i, hi, ?_⟩
    rw [sat_eq_card I hc, hc p] at hlt
    rw [sat_eq_card I hc]
    exact (key _ _).1 hlt
  · intro h N' hN p hp
    obtain ⟨i, hi, hle⟩ := h N' hN p hp
    refine ⟨i, hi, ?_⟩
    rw [sat_eq_card I hc] at hle
    rw [sat_eq_card I hc, hc p]
    exact (key _ _).2 hle
